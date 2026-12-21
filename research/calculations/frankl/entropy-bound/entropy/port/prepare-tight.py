"""Specialize our conditional amplification proofs to the improved mask cost.

The original proofs remain usable independently. All generated theorems must
be rechecked in Lean. These edits only affect our local scratch arguments.
"""
from pathlib import Path
import re
here=Path(__file__).resolve().parent
src=here.parent/'bridge'
out=here/'adapted'
def get(key):
    return (src/('Mask'+key+'.lean')).read_text()
def put(key,text):
    name=out/('Tight'+key+'.lean')
    if not name.exists() or name.read_text()!=text:
        name.write_text(text)
def adapted(text):
    for old,new in [
        ('MaskBound', 'TightBound'),
        ('MaskTransport', 'TightTransport'),
        ('4 * (1 - P M) + 3 *', '2 * (1 - P M) + 5 *'),
        ('4 * (1-w t) + 3 *', '2 * (1-w t) + 5 *'),
        ('4 * a + 3 * a', '2 * a + 5 * a'),
        ('4 + 3*', '2 + 5*')]:
        text=text.replace(old,new)
    return text
for key in ('Bound','Transport'):
    put(key,adapted(get(key)))
g=adapted(get('Growth')).replace('import MaskWeights','import MaskGrowth')
g=g[:g.index('/-- The overhead')]+g[g.index('private lemma power_growth'):]
put('Growth',g)
s=(out/'CoverMask.lean').read_text()
s=adapted(s).replace('MaskPost', 'TightPost').replace('posterior_upper ', 'posterior_upper_tight ')
s=s.replace('maskBound_of_cover','tightBound_of_cover').replace('0.4002','0.4005')
put('Cover',s)
def adjust(s):
    for old,new in [
        ('4003','4005'),('997/5000','199/1000'),('5997/997','1199/199'),
        ('3 * ((d:ℝ) - s*B.card)','5 * ((d:ℝ) - s*B.card)'),
        ('3 * (t-s*b)','5 * (t-s*b)'),
        ('6 * ((d:ℝ) - s*B.card)','10 * ((d:ℝ) - s*B.card)'),
        ('6*s*ε','10*s*ε'),('30/ε','18/ε'),
        ('3*s*L','5*s*L'),('3*(1-s*t)','5*(1-s*t)'),
        ('3*(199/1000)','5*(199/1000)'),('3*(1-199/1000*t)','5*(1-199/1000*t)'),
        ('general_log','tight_log'),('general_finite','tight_finite'),
        ('general_asymptotic','tight_asymptotic'),('asymptotic_from_mask','asymptotic_from_tight'),
        ('exact_ratio','tight_ratio'),('MaskStrong','TightStrong'),('MaskDecimal','TightDecimal')]:
        s=s.replace(old,new)
    return adapted(s)
s=get('Strong').replace('import MaskCanonical','import MaskCanonical\nimport TightGrowth')
s=s[:s.index('/-- A larger permitted')]+s[s.index('private lemma residual_loss'):]
put('Strong',adjust(s))
put('Decimal',adjust(get('Decimal')))
s=adjust(get('Thresholds'))
def map_exp(m):
    k=int(m[2])
    return m[1]+str({6:4,8:5,11:7,22:13,49:27,86:45,223:96,370:134,554:167}[k])
s=re.sub(r'(10\^|/100000\) )(\d+)',map_exp,s)
put('Thresholds',s)
