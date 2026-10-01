import importlib.util
import pathlib
import unittest

path = pathlib.Path(__file__).resolve().parents[1] / 'scripts/check_source.py'
spec = importlib.util.spec_from_file_location('source_gate', path)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

class SourceGateTests(unittest.TestCase):
    def test_nested_comments_and_strings_are_masked(self):
        text = '/- axiom /- sorry -/ unsafe -/\n-- admit\ndef s := "sorry \\" unsafe"\n'
        self.assertFalse(gate.FORBIDDEN.search(gate.mask_comments_and_strings(text)))

    def test_proof_escape_is_reported(self):
        for token in ['sorry', 'admit', 'axiom', 'unsafe', 'implemented_by', 'native_decide', 'debug.skipKernelTC']:
            with self.subTest(token=token):
                self.assertTrue(gate.FORBIDDEN.search(gate.mask_comments_and_strings('by ' + token)))

    def test_plural_audit_command_is_allowed(self):
        self.assertFalse(gate.FORBIDDEN.search('#print axioms ArithCoh.test'))

    def test_unterminated_comment_fails_closed(self):
        with self.assertRaises(ValueError):
            gate.mask_comments_and_strings('/- unterminated')

if __name__ == '__main__':
    unittest.main()
