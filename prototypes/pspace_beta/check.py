from pathlib import Path
import sys,subprocess
base=Path(__file__).resolve().parent
def run(*args):
    print('>>>',*args,flush=True)
    subprocess.run(args,cwd=base,check=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    extra=['--external'] if '--external' in sys.argv else []
    run(sys.executable,'-B','Hardness/pl.py')
    run(sys.executable,'-B','OrderTheory/verify.py')
    run(sys.executable,'-B','Hardness/schedules.py',*extra)
    if '--lean' in sys.argv:run('lean','+leanprover/lean4:v4.24.0','Hardness/Bridge.lean')
    print('OK')
