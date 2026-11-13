import importlib.util, tempfile, unittest
from pathlib import Path
spec=importlib.util.spec_from_file_location('installer',Path(__file__).with_name('install_sources.py')); mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
class InstallTests(unittest.TestCase):
    def fixture(self,root):
        target=root/'target';package=root/'packet';target.mkdir();package.mkdir();(target/'rr').mkdir();(target/'rr/Existing.lean').write_text('def old := 1\n');lake='name = "RequestProject"\n[[lean_lib]]\nname = "FaltingsRR"\nsrcDir = "rr"\nroots = ["Existing"]\n';(target/'lakefile.toml').write_text(lake);(package/'New.lean').write_text('import Existing\n')
        inv=dict(existing_owner_pins=[dict(path='rr/Existing.lean',git_blob_sha1=mod.blob((target/'rr/Existing.lean').read_bytes()))],lakefile_git_blob_sha1=mod.blob(lake.encode()),recovered_sources=[dict(module='New',package_path='New.lean',target_path='rr/New.lean',source_sha256=mod.sha((package/'New.lean').read_bytes()))],unresolved_imports=[])
        return target,package,inv
    def test_plan_is_readonly_and_extends_roots(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));w=mod.plan(t,p,i);self.assertFalse((t/'rr/New.lean').exists());self.assertEqual(len(w),2);self.assertIn('"Existing", "New"',w[-1][1].decode())
    def test_existing_owner_mismatch_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));(t/'rr/Existing.lean').write_text('def old := 2\n')
            with self.assertRaises(ValueError):mod.plan(t,p,i)
            self.assertFalse((t/'rr/New.lean').exists())
    def test_collision_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));(t/'rr/New.lean').write_text('keep me')
            with self.assertRaises(ValueError):mod.plan(t,p,i)
            self.assertEqual((t/'rr/New.lean').read_text(),'keep me')
    def test_unresolved_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));i['unresolved_imports']=['Missing']
            with self.assertRaises(ValueError):mod.plan(t,p,i)
    def test_source_hash_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));(p/'New.lean').write_text('bad')
            with self.assertRaises(ValueError):mod.plan(t,p,i)
    def test_escape_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            t,p,i=self.fixture(Path(d));i['recovered_sources'][0]['target_path']='../escape.lean'
            with self.assertRaises(ValueError):mod.plan(t,p,i)
if __name__=='__main__':unittest.main()
