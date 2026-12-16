"""Verify the archived materials without network access or external packages."""
from pathlib import Path
import hashlib, re, subprocess, sys, html, urllib.parse
from xml.etree import ElementTree as ET

base=Path(__file__).resolve().parents[1]

def require(ok,msg):
    if not ok:raise ValueError(msg)

def main():
    from restore import restore
    restore()
    sets=['kits/01-grid','kits/02-currents','kits/03-pads','kits/04-monitors','kits/05-stack','companions/one-face','companions/applied']
    counts=[44,14,7,11,11,5,3]
    entries=0
    lean=[]
    for name,n in zip(sets,counts):
        root=base/name
        files=list(root.rglob('*.lean'))
        modules=[p for p in files if p!=base/'kits/03-pads/formal/Run.lean']
        require(len(modules)==n,name)
        lean.extend(files)
        for mf in root.rglob('SHA256SUMS'):
            for row in mf.read_text().splitlines():
                if not row.strip():continue
                sha,f=row.split(None,1)
                p=(mf.parent/f).resolve()
                require(p.is_relative_to(root) and sha==hashlib.sha256(p.read_bytes()).hexdigest(),f)
                entries+=1
    require(len(lean)==len({hashlib.sha256(p.read_bytes()).hexdigest() for p in lean})==96,'distinct Lean files')
    for p in (base/'docs/distribution.sha256').read_text().splitlines():
        sha,f=p.split(None,1)
        require(hashlib.sha256((base/f).read_bytes()).hexdigest()==sha,f)
    for f in [base/'README.md',*(base/'docs').glob('*.md')]:
        for href in re.findall(r'\]\(([^)]+)\)',f.read_text()):
            if href.startswith(('https://','http://','#')):continue
            p,_,fragment=href.partition('#')
            path=(f.parent/urllib.parse.unquote(p)).resolve()
            require(path.is_relative_to(base) and path.exists(),(f,href))
            if fragment and path.suffix=='.md':
                require(fragment in [re.sub(r'[^\w -]','',m.lower()).replace(' ','-') for m in re.findall(r'^#+ (.+)$',path.read_text(),re.M)],href)
    lean_index=(base/'docs/LEAN.md').read_text()
    for p in lean:require('../'+p.relative_to(base).as_posix() in lean_index,p)
    ET.parse(base/'docs/swap.svg')
    for pdf in (base/'papers').glob('*.pdf'):
        require(pdf.read_bytes().startswith(b'%PDF-'),pdf)
    print(f'PASS  |  {entries} kit checksum entries, distribution hashes, local guide links and {len(lean)} Lean files')
    subprocess.run([sys.executable,'-B',str(base/'scripts/swap.py')],check=True)

if __name__=='__main__':main()
