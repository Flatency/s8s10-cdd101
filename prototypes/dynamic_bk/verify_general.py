"""Run from prototypes/dynamic_bk, CPython 3.12."""
import sys,os,subprocess,tempfile
from pathlib import Path
base=Path(__file__).resolve().parent

def run(*cmd,env=None):
    print('>>>',*cmd,flush=True)
    subprocess.run(cmd,cwd=base,env=env,check=True)
if __name__=='__main__':
    assert __debug__
    external='--external' in sys.argv
    extra=['--external'] if external else []
    py=[sys.executable,'-B']
    run(*py,'Relation/verify_trees.py')
    run(*py,'Relation/tower.py',*extra)
    run(*py,'BetaGeneral/matrix.py',*extra)
    run(*py,'Lineage/replay.py')
    run(*py,'Hardness/rack.py',*extra)
    for witness in ('Falsify/direct.py','Falsify/witness.py'):
        run(*py,witness,*([os.environ['BK_ROOT']] if external else []))
    if external:run(*py,'Lineage/survey.py',os.environ['BK_ROOT'])
    run(*py,'Dynamic/test.py','2','3','4')
    run(*py,'Dynamic/test.py')
    run(*py,'Relation/check.py')
    if '--lean' in sys.argv:
        lean=['lean','+leanprover/lean4:v4.24.0']
        for f in ['Relation/Order.lean','Relation/Tower.lean','Lineage/Probe.lean','Main/Visits.lean','Hardness/Rack.lean']:
            run(*lean,f)
        if external:
            pkg=Path(os.environ['CDD_REPO']).resolve()/'formalization/lean4/lean_pkg'
            name='ProofNoCaseATwoSubcases'
            with tempfile.TemporaryDirectory() as tmp:
                env=dict(os.environ,LEAN_PATH=tmp)
                run(*lean,'-R',pkg,'-o',Path(tmp)/(name+'.olean'),pkg/(name+'.lean'),env=env)
                run(*lean,'BetaGeneral/Strict.lean',env=env)
    print('OK',flush=True)
