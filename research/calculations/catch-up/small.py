from functools import cache
from itertools import combinations
def rest(S,x):
 return tuple(y for y in S if y!=x)
def choices(S,d):
 return [(x, -value(rest(S,x), x-d) if x>=d else value(rest(S,x), d-x)) for x in S]
@cache
def value(S,d):
 if d>sum(S):return -1
 if not S:return 0
 return max(y for x,y in choices(S,d))
def best(S,d):
 return [x for x,y in choices(S,d) if y==value(S,d)]
def outcomes(S):
 return ''.join('DWL'[value(S,i)] for i in range(0,max(S)+3))
