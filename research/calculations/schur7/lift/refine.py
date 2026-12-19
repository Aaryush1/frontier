from pathlib import Path
import sys
r=int(sys.argv[1] if len(sys.argv)>1 else 44)
pairs=[tuple(map(int,s.split()[:2]))for s in Path(f'vector-r{r}.tsv').read_text().splitlines()[1:] if int(s.split()[3])<0]
print('retry',len(pairs))
if not pairs:sys.exit()
s=Path('../audit/vector.cpp').read_text()
f='||'.join(f'(P=={p}&&k=={k})'for p,k in pairs)
s=s.replace('++count;S.init',f'if(!({f}))continue; ++count;S.init')
s=s.replace('vector-r','vector-retry-r')
Path('retry.cpp').write_text(s)
