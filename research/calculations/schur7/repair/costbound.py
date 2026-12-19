"""Unrestricted ordinary Schur repair with every isolated recolor bounded.
For a color c, E_i(c) counts incident monochromatic triples if i alone is set to c.
An UNSAT response excludes every complete repair using only labels of cost <= t,
regardless of Hamming radius, symmetry, center, or template.
"""
from satord import *
seed=read('pal1780.json')
cost=grades(seed)
for i in (161,188,349,376,537,706,1074,1243):
 print('E',i,*cost[i])
for t in [27,30,33,36,39,42]:
 dom=[[]]+[[c for c in range(7)if seed[i]==c or row[c]<=t]for i,row in enumerate(cost[1:],1)]
 z=attempt(dom,seed,lim=14000,tag='unrestricted t='+str(t))
 if z==None:break
