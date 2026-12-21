"""Prepare a stronger posterior bound without changing the verification predicates.

Ivers' published record forecasts, grid nodes, box assignments, packed pair
witnesses and log enclosures stay fixed. Change the dual columns and selected
record prices, and move the final two bands' boundary from .555 to .557.
"""
import json
from ast import literal_eval
from pathlib import Path
base=Path(__file__).resolve().parent

def replace_table(src, name, content):
    a=src.index(':= [\n',src.index('def '+name+' :'))+5
    b=src.index('\n]',a)
    return src[:a]+',\n'.join('  '+s for s in content)+src[b:]

def new_data(src):
    params=json.loads((base/'certificate-4005.json').read_text())
    s=src.replace('mNum := 2999; mDen := 5000','mNum := 5995; mDen := 10000')
    s=s.replace('Num := 555000;', 'Num := 557000;')
    for k in range(1,13):
        p=params[str(k)]
        prefix='band%02d'%k
        s=replace_table(s,prefix+'Cols',['(%d, %d, %d)'%tuple(row) for row in p['columns']])
        if not p['prices']:
            continue
        body=s.split('def '+prefix+'Recs :',1)[1].split(':= ',1)[1].split('\n]',1)[0]+']'
        rows=literal_eval(body.replace('⟨','(').replace('⟩',')'))
        for j,price in p['prices'].items():
            rows[int(j)]=rows[int(j)][:3]+tuple(price)
        s=replace_table(s,prefix+'Recs',['⟨'+', '.join(map(str,row))+'⟩' for row in rows])
    return s

def refine(name,t):
    if name=='YangZhangLemma4.lean':
        # The small-entropy calculation covers the slightly wider range m≥.5994.
        t=t.replace('4002','4003')
        t=t.replace("simp only [q0, q1, Z]; field_simp [hZ_pos.ne']", "simp only [q0, q1, ← add_div]; exact div_self hZ_pos.ne'")
        t=t.replace('2999 / 5000','5994 / 10000').replace('2999/5000','5994/10000')
        t=t.replace('1 / 2999','1 / 2997').replace(' = 1/2999',' ≤ 1/2997').replace('8 * 2999','8 * 2997')
        t=t.replace('2001 / 5000','4006 / 10000').replace('2 / 5 + 1 / 5000','2 / 5 + 6 / 10000')
        t=t.replace('(our frozen `cert_4003.json` WR target!)', '(strengthened threshold)')
    if name in ('YZSmall.lean','YangZhangReduction.lean','YZCertificate4002.lean'):
        t=t.replace('4002','4005').replace('yang_zhang_lemma4_4005','yang_zhang_lemma4_4003')
        t=t.replace('2999 / 5000','5995 / 10000').replace('2999/5000','5995/10000')
        t=t.replace('2001 / 5000','4005 / 10000').replace('2001/5000','4005/10000')
        t=t.replace('2 / 5 + 1 / 5000','2 / 5 + 5 / 10000')
        t=t.replace('F.card * 2001','F.card * 4005').replace('F.card : ℝ) * 2001','F.card : ℝ) * 4005')
        t=t.replace('card * 5000','card * 10000').replace('card : ℝ) * 5000','card : ℝ) * 10000')
        t=t.replace('555000 / 1000000','557000 / 1000000')
    if name=="YZBandSound.lean":
        t=t.replace("  convert hlt using 2\n  exact Fin.ext hd", """  have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext hd
  exact hlt.trans_eq (congrArg B.nodes hb.symm)""")
    if name=="YangZhangCore.lean":
        t=t.replace("; exact hcb.", "; simpa only [Bool.decide_eq_true] using hcb.")
    if name=='RationalLogCert.lean':
        a=t.index("  norm_num [checkCover, checkWeightedBox")
        b=t.index("\ntheorem smoke_weighted_box_cover",a)
        t=t[:a]+"  decide +kernel\n"+t[b:]
    if name=='YZCertificateData.lean':
        t=new_data(t)
    return t
