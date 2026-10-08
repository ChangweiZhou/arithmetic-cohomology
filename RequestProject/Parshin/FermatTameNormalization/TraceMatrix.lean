module
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace ArithCoh.Parshin.FermatTameNormalization

/-- The index paired with `i` by a Kummer trace: zero stays zero and every
positive index is paired with `n-i`. -/
def tracePartner {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n - i.val, by split_ifs <;> omega⟩

theorem tracePartner_involutive {n : ℕ} (hn : 0 < n) :
    Function.Involutive (tracePartner hn) := by
  intro i
  apply Fin.ext
  simp only [tracePartner]
  split_ifs <;> omega

def tracePartnerEquiv {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) :=
  { toFun := tracePartner hn
    invFun := tracePartner hn
    left_inv := tracePartner_involutive hn
    right_inv := tracePartner_involutive hn }

@[simp] theorem tracePartnerEquiv_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    tracePartnerEquiv hn i = tracePartner hn i := rfl

theorem tracePartner_eq_iff {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    i = tracePartner hn j ↔ i.val + j.val = 0 ∨ i.val + j.val = n := by
  rw [Fin.ext_iff]
  simp only [tracePartner]
  split_ifs <;> omega

/-- For two indices below `n`, the only possible multiples of `n` in their
sum are zero and `n`. -/
theorem dvd_fin_add_iff {n : ℕ} (_hn : 0 < n) (i j : Fin n) :
    n ∣ i.val + j.val ↔ i.val + j.val = 0 ∨ i.val + j.val = n := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : k = 0
    · left
      simpa [hk0] using hk
    by_cases hk1 : k = 1
    · right
      simpa [hk1] using hk
    have htwo : 2 ≤ k := by omega
    have hm := Nat.mul_le_mul_left n htwo
    omega
  · rintro (h | h)
    · rw [h]; exact dvd_zero n
    · rw [h]

/-- Determinant of a diagonal matrix after the trace partner permutation.
This generic matrix lemma does not assign any trace values. -/
theorem det_partner_diagonal {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n)
    (d : Fin n → F) :
    ((Matrix.diagonal d).submatrix id (tracePartnerEquiv hn)).det =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : F) * ∏ i, d i := by
  rw [Matrix.det_permute', Matrix.det_diagonal]

/-- Product of the diagonal entries arising from the actual Kummer power trace. -/
theorem prod_kummer_diagonal {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n)
    (x c : F) :
    (∏ i : Fin n, if i.val = 0 then x else x * c) = x ^ n * c ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Fin.prod_univ_succ, Fin.val_zero, ite_true, Fin.val_succ,
      Nat.succ_ne_zero, ite_false, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
    rw [mul_pow, pow_succ]
    ring

section TraceBaseChange

variable {R F B E : Type*} [CommRing R] [CommRing F] [CommRing B] [CommRing E]
  [Algebra R F] [Algebra R B] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
  {n : ℕ}

/-- Compatible actual bases identify multiplication matrices under the scalar
map. This avoids assuming a trace formula or any localization comparison. -/
theorem leftMulMatrix_map_of_compatible_bases
    (bR : Module.Basis (Fin n) R B) (bF : Module.Basis (Fin n) F E)
    (f : B →ₐ[R] E) (hb : ∀ i, f (bR i) = bF i) (x : B) :
    Algebra.leftMulMatrix bF (f x) = (Algebra.leftMulMatrix bR x).map (algebraMap R F) := by
  have hrepr (z : B) (i : Fin n) : bF.repr (f z) i = algebraMap R F (bR.repr z i) := by
    have hsum : f z = ∑ j : Fin n, algebraMap R F (bR.repr z j) • bF j := by
      calc
        f z = f (∑ j : Fin n, bR.repr z j • bR j) := congrArg f (bR.sum_repr z).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, hb]
          exact (IsScalarTower.algebraMap_smul F _ _).symm
    rw [hsum]
    simp only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, ← hb j, ← map_mul, hrepr]

/-- Actual algebra traces agree under a scalar map whenever compatible full
bases are supplied. In particular this bridges an integral normalization's
intrinsic trace with the trace of its full fraction-field algebra. -/
theorem trace_map_of_compatible_bases
    (bR : Module.Basis (Fin n) R B) (bF : Module.Basis (Fin n) F E)
    (f : B →ₐ[R] E) (hb : ∀ i, f (bR i) = bF i) (x : B) :
    Algebra.trace F E (f x) = algebraMap R F (Algebra.trace R B x) := by
  rw [Algebra.trace_eq_matrix_trace bF, Algebra.trace_eq_matrix_trace bR,
    leftMulMatrix_map_of_compatible_bases bR bF f hb,
    AddMonoidHom.map_trace]

/-- Compatible actual bases transport the intrinsic integral trace pairing. -/
theorem traceMatrix_map_of_compatible_bases
    (bR : Module.Basis (Fin n) R B) (bF : Module.Basis (Fin n) F E)
    (f : B →ₐ[R] E) (hb : ∀ i, f (bR i) = bF i) :
    (Algebra.traceMatrix R bR).map (algebraMap R F) = Algebra.traceMatrix F bF := by
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [← trace_map_of_compatible_bases bR bF f hb, map_mul, hb, hb]

/-- The intrinsic integral discriminant is identified by compatible full
bases, without assuming its value or desired exponent. -/
theorem discr_map_of_compatible_bases
    (bR : Module.Basis (Fin n) R B) (bF : Module.Basis (Fin n) F E)
    (f : B →ₐ[R] E) (hb : ∀ i, f (bR i) = bF i) :
    algebraMap R F (Algebra.discr R bR) = Algebra.discr F bF := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det,
    ]
  change ((Algebra.traceMatrix R bR).map (algebraMap R F)).det = _
  rw [traceMatrix_map_of_compatible_bases bR bF f hb]

end TraceBaseChange

end ArithCoh.Parshin.FermatTameNormalization
