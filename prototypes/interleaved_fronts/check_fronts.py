import sys,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent

def run(*cmd):
    print('>>>',*cmd[1:],flush=True)
    subprocess.run(cmd,check=True,cwd=root)

if __name__=='__main__':
    assert __debug__
    py=(sys.executable,'-B')
    if '--lean' in sys.argv:
        for name in ('Interleave/Projection.lean',):
            run('lean','+leanprover/lean4:v4.24.0',name)
    for case in ('Strands/reflections.py','Interleave/virtual.py','Interleave/prune.py'):
        run(*py,case)
    extra=['--long'] if '--long' in sys.argv else []
    run(*py,'Interleave/test_order.py',*extra)
    print('OK')
