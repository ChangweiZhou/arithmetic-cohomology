module

public import RequestProject.SerreLambda.DualConormalFrame

/-!
# The actual common-ideal conormal transition

Regular equation bases are transported only along their proved equality with
one fixed ideal. Their matrix is computed on the actual classes in I/I².
The dual transition then follows from the existing determinant-frame theorem.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B] {n : ℕ}

/-- The actual equation basis on a fixed ideal, by canonical equality transport. -/
def regularConormalBasisOfIdeal (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    Module.Basis (Fin n) (B ⧸ I) I.Cotangent := by
  subst I
  exact regularConormalBasis f hf

/-- Equality transport preserves the literal equation class, not just its span. -/
theorem regularConormalBasisOfIdeal_apply (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hI : familyIdeal f = I)
    (i : Fin n) :
    regularConormalBasisOfIdeal f hf I hI i =
      I.toCotangent ⟨f i, hI ▸ (familyEquation f i).property⟩ := by
  subst I
  simp only [regularConormalBasisOfIdeal, regularConormalBasis, Module.Basis.mk_apply,
    familyClass, familyEquation]

/-- The canonical identification of the actual dual conormal determinants for
an equality of ideals. Its scalar compatibility is given below. -/
def conormalDualTransport (n : ℕ) {I J : Ideal B} (h : I = J) :
    Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent) ≃+
      Module.Dual (B ⧸ J) (⋀[B ⧸ J]^n J.Cotangent) := by
  subst J
  exact AddEquiv.refl _

@[simp] theorem conormalDualTransport_refl (n : ℕ) (I : Ideal B)
    (φ : Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent)) :
    conormalDualTransport n (rfl : I = I) φ = φ := rfl

/-- Scalars are carried by the canonical quotient-ring identification. -/
theorem conormalDualTransport_mk_smul (n : ℕ) {I J : Ideal B} (h : I = J)
    (b : B) (φ : Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent)) :
    conormalDualTransport n h (Ideal.Quotient.mk I b • φ) =
      Ideal.quotEquivOfEq h (Ideal.Quotient.mk I b) • conormalDualTransport n h φ := by
  subst J
  rfl

/-- Full scalar compatibility with the canonical quotient-ring identification. -/
theorem conormalDualTransport_smul (n : ℕ) {I J : Ideal B} (h : I = J)
    (b : B ⧸ I) (φ : Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent)) :
    conormalDualTransport n h (b • φ) =
      Ideal.quotEquivOfEq h b • conormalDualTransport n h φ := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact conormalDualTransport_mk_smul n h b φ

/-- The transported functional is normalized against the transported actual basis. -/
@[simp] theorem conormalDualTransport_normalized (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hI : familyIdeal f = I) :
    conormalDualTransport n hI (normalizedDualGenerator (regularConormalBasis f hf)) =
      normalizedDualGenerator (regularConormalBasisOfIdeal f hf I hI) := by
  subst I
  rfl

/-- The equation relation survives literally in the genuine conormal module. -/
theorem regularConormalBasisOfIdeal_sum (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j)
    (i : Fin n) :
    regularConormalBasisOfIdeal g hg I hgI i =
      ∑ j, Ideal.Quotient.mk I (a i j) • regularConormalBasisOfIdeal f hf I hfI j := by
  simp_rw [regularConormalBasisOfIdeal_apply]
  have heq : (⟨g i, hgI ▸ (familyEquation g i).property⟩ : I) =
      ∑ j, a i j • (⟨f j, hfI ▸ (familyEquation f j).property⟩ : I) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using ha i
  rw [heq, map_sum]
  simp only [map_smul]
  rfl

/-- Column coordinates are the transpose of the equation-coefficient matrix,
reduced through the canonical quotient map. -/
theorem regularConormalBasisOfIdeal_toMatrix (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    (regularConormalBasisOfIdeal f hf I hfI).toMatrix
      (regularConormalBasisOfIdeal g hg I hgI) = a.transpose.map (Ideal.Quotient.mk I) := by
  classical
  ext i j
  rw [Module.Basis.toMatrix_apply, regularConormalBasisOfIdeal_sum f g hf hg I hfI hgI a ha]
  exact congrFun ((regularConormalBasisOfIdeal f hf I hfI).repr_sum_self
    (fun k => Ideal.Quotient.mk I (a j k))) i

/-- The actual basis-transition determinant is the reduction of det(A). -/
theorem regularConormalBasisOfIdeal_det (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    ((regularConormalBasisOfIdeal f hf I hfI).toMatrix
      (regularConormalBasisOfIdeal g hg I hgI)).det = Ideal.Quotient.mk I a.det := by
  rw [regularConormalBasisOfIdeal_toMatrix f g hf hg I hfI hgI a ha]
  simpa only [RingHom.mapMatrix_apply, Matrix.det_transpose] using
    ((Ideal.Quotient.mk I).map_det a.transpose).symm

/-- The inverse-determinant transition as an equality of actual functionals.
No inverse of A over B is assumed or chosen. -/
theorem normalizedDualGenerator_equations (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    normalizedDualGenerator (regularConormalBasisOfIdeal f hf I hfI) =
      Ideal.Quotient.mk I a.det •
        normalizedDualGenerator (regularConormalBasisOfIdeal g hg I hgI) := by
  rw [normalizedDualGenerator_change_basis
    (regularConormalBasisOfIdeal g hg I hgI) (regularConormalBasisOfIdeal f hf I hfI),
    regularConormalBasisOfIdeal_det f g hf hg I hfI hgI a ha]

/-- The verified recursive-resolution reversal factor is common to both
presentations and commutes with their genuine determinant transition. -/
theorem signedNormalizedDualGenerator_equations (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    (-1 : B ⧸ I) ^ (n * (n - 1) / 2) •
        normalizedDualGenerator (regularConormalBasisOfIdeal f hf I hfI) =
      Ideal.Quotient.mk I a.det • ((-1 : B ⧸ I) ^ (n * (n - 1) / 2) •
        normalizedDualGenerator (regularConormalBasisOfIdeal g hg I hgI)) := by
  rw [normalizedDualGenerator_equations f g hf hg I hfI hgI a ha]
  exact smul_comm _ _ _

end ArithCoh.SerreLambda.ExtEquationChange
