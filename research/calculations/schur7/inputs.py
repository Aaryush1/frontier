"""Rebuild local inputs from a separate checkout of daniel-munro/leaps-in-bounds.
Calls no network services. All words are validated by normalized SHA-256.
"""
from pathlib import Path
import json,hashlib,sys
def write(path,text):
 if path.exists() and path.read_text()!=text:
  if ''.join(path.read_text().split())!=''.join(text.split()):raise RuntimeError(f'{path} already exists with different data')
 else:path.write_text(text)
def load(folder):
 for ident,length,digest in (line.split()for line in Path('input-digests.txt').read_text().splitlines()):
  src=folder/('schur-'+ident+'.txt')
  if not src.exists():src=folder/(ident+'.txt')
  data=src.read_text()
  w=''.join(data.split())
  assert len(w)==int(length) and hashlib.sha256(w.encode()).hexdigest()==digest,ident
  write(Path('template')/(ident+'.txt'),data)
  if ident=='7-lower-1778':
   write(Path('base.json'),json.dumps({'colors':list(map(int,w))},separators=(',',':'))+'\n')
  if ident=='6-lower-545':write(Path('Ese545.txt'),w+'\n')
def seeds():
 root=Path('audit/seeds');root.mkdir(exist_ok=True)
 for p in range(1780,1787):
  w=json.loads(Path(f'repair/pal{p}.json').read_text())['colors']
  assert len(w)==p-1
  write(root/f'{p}.txt',''.join(map(str,w))+'\n')
def near():
 p=1787;k=358
 x=json.loads(Path(f'lift/v{p}.json').read_text())['colors']
 w=[x[i*k%p-1]for i in range(1,1780)]
 write(Path('lift/near-1787-358-invalid.json'),json.dumps({'colors':w}))
if __name__=='__main__':
 if sys.argv[1]=='seeds':seeds()
 elif sys.argv[1]=='near':near()
 else:load(Path(sys.argv[1]))
