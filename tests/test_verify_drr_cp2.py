from pathlib import Path
import subprocess,sys,json,os
from tempfile import TemporaryDirectory

SCRIPT=str(Path(__file__).resolve().parents[1] / 'scripts' / 'verify_drr_cp2.py')

def setup(root, text, audit=None):
    p=root/'RequestProject'/'Demo';p.mkdir(parents=True)
    (p/'Core.lean').write_text(text)
    (root/'lean-toolchain').write_text('leanprover/lean4:v4.28.0\n')
    (root/'lake-manifest.json').write_text('{}')
    if audit: (p/'CoreAudit.lean').write_text(audit)

def call(root,*opts,env=None):
    c=subprocess.run([sys.executable,SCRIPT,'--root',str(root),'--stage','RequestProject.Demo.Core',*opts],capture_output=True,text=True,env=env)
    try: result=json.loads(c.stdout)
    except Exception as e: raise AssertionError(f'non-JSON {c.stdout} / {c.stderr}') from e
    return c.returncode,result

def test_dry_run_is_never_pass():
    with TemporaryDirectory() as temp:
        r=Path(temp);setup(r,'module\npublic import Mathlib\ntheorem true_statement : True := trivial\n')
        code,obj=call(r,'--dry-run')
        assert code==0 and obj['phase']=='plan_only'
        assert obj['passed'] is False and obj['kernel_verified'] is False
        assert obj['source_files']==1

def test_missing_import_is_rejected():
    with TemporaryDirectory() as temp:
        r=Path(temp);setup(r,'module\npublic import RequestProject.Demo.Missing\n')
        code,obj=call(r,'--dry-run')
        assert code==2 and obj['phase']=='source_gate' and 'Missing' in obj['error']

def test_proof_escape_is_rejected_but_comments_ignored():
    with TemporaryDirectory() as temp:
        r=Path(temp);setup(r,'module\n/- sorry /- axiom -/ -/\ntheorem p : True := by\n  sorry\n')
        code,obj=call(r,'--dry-run')
        assert code==2 and obj['phase']=='source_gate' and 'sorry' in obj['error']
        (r/'RequestProject/Demo/Core.lean').write_text('module\n/- sorry /- axiom -/ -/\ntheorem p : True := trivial\n')
        code,obj=call(r,'--dry-run')
        assert code==0 and obj['phase']=='plan_only'

def test_missing_lean_fails_closed():
    with TemporaryDirectory() as temp:
        r=Path(temp);setup(r,'module\npublic import Mathlib\ntheorem p : True := trivial\n')
        (r/'no-tools').mkdir()
        code,obj=call(r,env={**os.environ,'PATH':str(r/'no-tools')})
        assert code==2 and obj['phase']=='preflight' and obj['passed'] is False

def test_bound_rejected():
    with TemporaryDirectory() as temp:
        r=Path(temp);setup(r,'module\n')
        c=subprocess.run([sys.executable,SCRIPT,'--root',str(r),'--stage','RequestProject.Demo.Core','--timeout','301'],capture_output=True,text=True)
        assert c.returncode==2 and '300' in c.stderr

def test_plane_family_dry_run():
    """The new plane family must be ordered, and never report a Lean receipt."""
    with TemporaryDirectory() as temp:
        root = Path(temp)
        folder = root / 'RequestProject' / 'Mumford'
        folder.mkdir(parents=True)
        modules = (
            'PrincipalConormalUnit',
            'PrincipalConormalNormalDualUnit',
            'PlaneEquationUnitAdjunction',
            'PlanePresentationUnitComparison',
            'PlaneSeparateAdjunctionTransport',
            'PlaneSeparateAdjunctionTensor',
            'PlaneSeparateAdjunctionTensorEquiv',
        )
        for name in modules:
            (folder / (name + '.lean')).write_text('module\n')
        (root / 'lean-toolchain').write_text('leanprover/lean4:v4.28.0\n')
        (root / 'lake-manifest.json').write_text('{}')
        done = subprocess.run(
            [sys.executable, SCRIPT, '--root', str(root), '--family',
             'plane', '--dry-run'], capture_output=True, text=True)
        result = json.loads(done.stdout)
        assert done.returncode == 0
        assert result['phase'] == 'plan_only'
        assert not result['passed'] and not result['kernel_verified']
        assert [module.rsplit('.', 1)[-1] for module in result['stages']] == list(modules)
