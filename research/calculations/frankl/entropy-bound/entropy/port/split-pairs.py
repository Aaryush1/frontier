"""Divide three large Ivers modules into two compilation units each.

This only moves whole row proofs across a module boundary. It preserves
all witness integers, verifier calls and row bounds verbatim.
"""
from pathlib import Path
src=Path(__file__).resolve().parent/'adapted'
note='/- Luke Ivers, Frankl4002, Apache-2.0. Compilation unit split for memory by OpenAI GPT-6. -/\n'
for k in (4,5,6):
    name='YZPairs%02d'%k
    old=(src/(name+'.lean')).read_text()
    start=old.index('private def r000_b0_ws')
    boundary=old.index('private def r045_b0_ws')
    header=old[:start]
    prefix=old[start:boundary]
    left=note+header+prefix.replace('private theorem row_','theorem row_')+'end '+name+'\n\nend\n'
    right=note+header.replace('public import YZCertificateData','public import '+name+'Block')+old[boundary:]
    assert left.count('theorem row_')==45
    assert left.count('decide +kernel')+right.count('decide +kernel')==old.count('decide +kernel')
    assert left.count('RowRangeValid')+right.count('RowRangeValid')==old.count('RowRangeValid')
    (src/(name+'Block.lean')).write_text(left)
    (src/(name+'.lean')).write_text(right)
