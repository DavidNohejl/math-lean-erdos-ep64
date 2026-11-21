import os
import sys, re
from fractions import Fraction as Fr
from score_leaf import parse, build, orient, G

_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hkrules.py')).read()
_src = _src.replace("    def send(a, b, x):\n        ch[a] -= x; ch[b] += x", "    def send(a, b, x):\n        ch[a] -= x; ch[b] += x; LOG.append(('f',a,b,x))")
_src = _src.replace("        def give(face, x): ch[face] += x", "        def give(face, x, _v=v): ch[face] += x; LOG.append(('v',_v,face,x))")
_src = _src.replace("    for v in range(g.n):\n        fs = g.inc[v]; ss", "    for v in range(g.n):\n        if len(g.rot[v])<3: continue\n        fs = g.inc[v]; ss")
_src = _src.replace("    for f in range(g.nf):\n        if S[f] == 3:", "    for f in range(g.nf):\n      try:\n        if S[f] == 3:")
_src = _src.replace("    for v in range(g.n):\n        if len(g.rot[v])<3: continue", "      except (IndexError,StopIteration): unc.append(('err',f))\n    for v in range(g.n):\n        if len(g.rot[v])<3: continue", 1)
LOG = []; _ns = {'LOG': LOG}; exec(compile(_src, 'hk_log', 'exec'), _ns); dis = _ns['discharge']

CAP = {4: Fr(4, 3), 5: Fr(2, 3), 3: Fr(1), 6: Fr(0), 7: Fr(4), 8: Fr(4), 9: Fr(7, 3), 10: Fr(2), 11: Fr(2), 12: Fr(0), 13: Fr(0)}
