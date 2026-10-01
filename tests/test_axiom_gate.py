import pathlib
import sys
import unittest
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'scripts'))
from check_axioms import check

class AxiomGateTests(unittest.TestCase):
    source = '#print axioms ArithCoh.test\n'
    def test_allowed_receipt(self):
        self.assertTrue(check(self.source, "'ArithCoh.test' depends on axioms: [propext,\n Classical.choice, Quot.sound]")['passed'])
    def test_empty_axiom_set(self):
        self.assertTrue(check(self.source, "'ArithCoh.test' does not depend on any axioms")['passed'])
    def test_missing_receipt_fails(self):
        self.assertFalse(check(self.source, '')['passed'])
    def test_extra_receipt_fails(self):
        log = "'ArithCoh.test' depends on axioms: []\n'Other.test' depends on axioms: []"
        self.assertFalse(check(self.source, log)['passed'])
    def test_sorry_axiom_fails(self):
        self.assertFalse(check(self.source, "'ArithCoh.test' depends on axioms: [sorryAx]")['passed'])
    def test_duplicate_request_requires_two_receipts(self):
        self.assertFalse(check(self.source * 2, "'ArithCoh.test' depends on axioms: []")['passed'])
    def test_error_fails_even_with_receipt(self):
        self.assertFalse(check(self.source, "error: failure\n'ArithCoh.test' depends on axioms: []")['passed'])
    def test_apostrophe_in_name(self):
        self.assertTrue(check("#print axioms ArithCoh.H'map\n", "'ArithCoh.H'map' depends on axioms: []")['passed'])
    def test_no_requests_fails_closed(self):
        with self.assertRaises(ValueError):
            check('/- #print axioms ArithCoh.test -/', '')

if __name__ == '__main__':
    unittest.main()
