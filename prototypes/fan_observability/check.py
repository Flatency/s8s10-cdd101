"""Reproduce the new results without network access. Run with assertions on."""
from pathlib import Path
import argparse
import subprocess
import sys

root = Path(__file__).resolve().parent

def run(*cmd, cwd=root):
    print('>>>',*map(str,cmd),flush=True)
    subprocess.run(cmd,cwd=cwd,check=True)

if __name__ == '__main__':
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',action='store_true')
    parser.add_argument('--rust',action='store_true')
    parser.add_argument('--pspace',action='store_true')
    a=parser.parse_args()
    py=(sys.executable,'-B')
    for name in ('Insulate/audit.py','Germs/skip.py','FreeRack/blocks.py',
                 'RackTest/direction.py','RackTest/ld_witness.py',
                 'RackTest/free.py','RackTest/growth.py'):
        run(*py,name,*(["--pspace"] if a.pspace and name=="Germs/skip.py" else []))
    if a.lean:
        for name in ('Germs/High.lean','FreeRack/Free.lean','Hardness/Rack.lean'):
            run('lean','+leanprover/lean4:v4.24.0',name)
    if a.rust:
        from tempfile import TemporaryDirectory
        temp=TemporaryDirectory()
        tmp=Path(temp.name)
        win=sys.platform=='win32'
        ext='.exe' if win else ''
        rust=['rustc','--edition','2021','-C','opt-level=3','-C','debug-assertions=yes']
        if win: rust+=['-C','link-arg=/STACK:33554432']
        p=root/'Insulate'
        run(*rust,'survey.rs','-o',tmp/('survey'+ext),cwd=p)
        run(*py,'audit.py',tmp/('survey'+ext),'7507','100','300',cwd=p)
        p=root/'RackTest'
        run(*rust,'probe.rs','-o',tmp/('probe'+ext),cwd=p)
        for seed,count,limit,mode in [('121','160','1100','direct'),('1018','160','1300','targeted')]:
            run(*py,'audit_exact.py',tmp/('probe'+ext),seed,count,limit,mode,cwd=p)
        temp.cleanup()
    print('All selected checks passed.')
