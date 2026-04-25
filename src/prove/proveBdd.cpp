/****************************************************************************
  FileName     [ proveBdd.cpp ]
  PackageName  [ prove ]
  Synopsis     [ For BDD-based verification ]
  Author       [ ]
  Copyright    [ Copyright(c) 2023-present DVLab, GIEE, NTU, Taiwan ]
****************************************************************************/

#include "bddMgrV.h"
#include "gvMsg.h"
// #include "gvNtk.h"
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

#include "cirGate.h"
#include "cirMgr.h"
#include "util.h"

using namespace gv::cir;

namespace {

unsigned
getPiLevel(unsigned i) {
    return bddMgrV->getBddNodeV(cirMgr->getPi(i)->getGid()).getLevel();
}

unsigned
getCsLevel(unsigned i) {
    return bddMgrV->getBddNodeV(cirMgr->getRo(i)->getGid()).getLevel();
}

unsigned
getCsStartLevel() {
    return cirMgr->getNumPIs() + 1;
}

unsigned
getCsEndLevel() {
    return cirMgr->getNumPIs() + cirMgr->getNumLATCHs();
}

unsigned
getNsStartLevel() {
    return cirMgr->getNumPIs() + cirMgr->getNumLATCHs() + 1;
}

BddNodeV
makeLevelCube(const BddNodeV& cube, unsigned begin, unsigned end) {
    BddNodeV result = BddNodeV::_one;
    for (unsigned level = begin; level <= end; ++level) {
        const BddNodeV support = bddMgrV->getSupport(level);
        result &= ((cube & support) == BddNodeV::_zero) ? ~support : support;
    }
    return result;
}

string
makePattern(const BddNodeV& cube, unsigned begin, unsigned end) {
    string pattern;
    for (unsigned level = begin; level <= end; ++level) {
        const BddNodeV support = bddMgrV->getSupport(level);
        pattern += ((cube & support) == BddNodeV::_zero) ? '0' : '1';
    }
    return pattern;
}

BddNodeV
csToNs(BddNodeV cs) {
    if (cirMgr->getNumLATCHs() == 0 || cs.getLevel() == 0)
        return cs;

    bool moved             = false;
    BddNodeV ns            = cs.nodeMove(getCsStartLevel(), getNsStartLevel(), moved);
    return moved ? ns : cs;
}

}  // namespace

void BddMgrV::buildPInitialState() {
    _initState = BddNodeV::_one;
    for (unsigned i = 0, n = cirMgr->getNumLATCHs(); i < n; ++i)
        _initState &= ~getBddNodeV(cirMgr->getRo(i)->getGid());

    _reachStates.clear();
    _reachStates.push_back(_initState);
    _isFixed = (cirMgr->getNumLATCHs() == 0);
}

void BddMgrV::buildPTransRelation() {
    _tri = BddNodeV::_one;
    for (unsigned i = 0, n = cirMgr->getNumLATCHs(); i < n; ++i) {
        BddNodeV nsVar  = getBddNodeV(cirMgr->getRi(i)->getName());
        BddNodeV nsFunc = getBddNodeV(cirMgr->getRi(i)->getGid());
        assert(nsVar() && nsFunc());
        _tri &= ~(nsVar ^ nsFunc);
    }

    _tr = _tri;
    for (unsigned i = 0, n = cirMgr->getNumPIs(); i < n; ++i)
        _tr = _tr.exist(getPiLevel(i));
}

BddNodeV BddMgrV::restrict(const BddNodeV& f, const BddNodeV& g) {
    if (g == BddNodeV::_zero) {
        cout << "Error in restrict!!" << endl;
    }
    if (g == BddNodeV::_one) {
        return f;
    }
    if (f == BddNodeV::_zero || f == BddNodeV::_one) {
        return f;
    }
    unsigned a = g.getLevel();
    if (g.getLeftCofactor(a) == BddNodeV::_zero) {
        return restrict(f.getRightCofactor(a), g.getRightCofactor(a));
    }
    if (g.getRightCofactor(a) == BddNodeV::_zero) {
        return restrict(f.getLeftCofactor(a), g.getLeftCofactor(a));
    }
    if (f.getLeftCofactor(a) == f.getRightCofactor(a)) {
        return restrict(f, g.getLeftCofactor(a) | g.getRightCofactor(a));
    }
    BddNodeV newNode =
        (~getSupport(a)& restrict(f.getRightCofactor(a),
                                  g.getRightCofactor(a))) |
        (getSupport(a)& restrict(f.getLeftCofactor(a), g.getLeftCofactor(a)));
    return newNode;
}

void BddMgrV::buildPImage(int level) {
    if (_reachStates.empty())
        _reachStates.push_back(_initState);

    for (int i = 0; i < level && !_isFixed; ++i) {
        BddNodeV nextState = ns_to_cs(find_ns(_reachStates.back()));
        BddNodeV reached   = _reachStates.back() | nextState;

        if (reached == _reachStates.back()) {
            _isFixed = true;
            cout << "Fixed point is reached (time : "
                 << _reachStates.size() - 1 << ")" << endl;
            break;
        }
        _reachStates.push_back(reached);
    }
}

void BddMgrV::runPCheckProperty(const string& name, BddNodeV monitor) {
    BddNodeV badStates = getPReachState() & monitor;
    if (badStates == BddNodeV::_zero) {
        if (_isFixed)
            cout << "Monitor \"" << name << "\" is safe." << endl;
        else
            cout << "Monitor \"" << name << "\" is safe up to time "
                 << _reachStates.size() - 1 << "." << endl;
        return;
    }

    cout << "Monitor \"" << name << "\" is violated." << endl;
    cout << "Counter Example:" << endl;

    size_t badTime = 0;
    for (; badTime < _reachStates.size(); ++badTime)
        if ((_reachStates[badTime] & monitor) != BddNodeV::_zero)
            break;

    vector<string> inputPatterns(badTime + 1);
    const unsigned numPIs     = cirMgr->getNumPIs();
    const unsigned numLatches = cirMgr->getNumLATCHs();

    BddNodeV badCube = (_reachStates[badTime] & monitor).getCube(0);
    if (numPIs > 0)
        inputPatterns[badTime] = makePattern(badCube, 1, numPIs);

    BddNodeV targetCs = (numLatches == 0)
                            ? BddNodeV::_one
                            : makeLevelCube(badCube, getCsStartLevel(),
                                            getCsEndLevel());

    for (size_t t = badTime; t > 0; --t) {
        BddNodeV targetNs = csToNs(targetCs);
        BddNodeV trans    = _reachStates[t - 1] & _tri & targetNs;
        if (trans == BddNodeV::_zero)
            break;

        BddNodeV transCube = trans.getCube(0);
        if (numPIs > 0)
            inputPatterns[t - 1] = makePattern(transCube, 1, numPIs);
        targetCs = makeLevelCube(transCube, getCsStartLevel(),
                                 getCsEndLevel());
    }

    for (size_t t = 0; t < inputPatterns.size(); ++t)
        cout << t << ": " << inputPatterns[t] << endl;
}

BddNodeV
BddMgrV::find_ns(BddNodeV cs) {
    BddNodeV ns = cs & _tr;
    for (unsigned i = 0, n = cirMgr->getNumLATCHs(); i < n; ++i)
        ns = ns.exist(getCsLevel(i));
    return ns;
}

BddNodeV
BddMgrV::ns_to_cs(BddNodeV ns) {
    if (cirMgr->getNumLATCHs() == 0 || ns.getLevel() == 0)
        return ns;

    bool moved = false;
    BddNodeV cs = ns.nodeMove(getNsStartLevel(), getCsStartLevel(), moved);
    return moved ? cs : ns;
}
