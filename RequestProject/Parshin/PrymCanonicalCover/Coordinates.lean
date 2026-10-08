import RequestProject.Parshin.PrymDoubleConic.FrameRingLink
import Mathlib.RingTheory.AdjoinRoot

/-!
The actual two-equation coordinate ring of the canonical ramified cover.
The relation z²=w is imposed by a monic polynomial over the already proved
weighted double-conic ring. Both substitutions and their inverse laws are
derived, so the ordinary (2,4) presentation is not an input. These are ring
statements; weighted Proj, adjunction, and smooth proper curves are separate
geometric realizations.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ArithCoh.Parshin.PrymCanonicalCover
open MvPolynomial
open PrymDoubleConic

variable {R : Type*} [CommRing R]

def coverQuadratic (s : R) : MvPolynomial (Fin 4) R :=
  X 0 * X 2 - X 1 ^ 2 - C s * X 3 ^ 2

def coverQuartic : MvPolynomial (Fin 4) R :=
  X 3 ^ 4 - pencilQuartic

def coverIdeal (s : R) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span {coverQuadratic s, coverQuartic (R := R)}

abbrev CoverCoordinateRing (s : R) := MvPolynomial (Fin 4) R ⧸ coverIdeal s

def coverVariable (s : R) (i : Fin 4) : CoverCoordinateRing s :=
  Ideal.Quotient.mk (coverIdeal s) (X i)

def coverQuarticValue (s : R) : CoverCoordinateRing s :=
  Ideal.Quotient.mk (coverIdeal s) pencilQuartic

theorem cover_conic_relation (s : R) :
    coverVariable s 0 * coverVariable s 2 - coverVariable s 1 ^ 2 =
      algebraMap R (CoverCoordinateRing s) s * coverVariable s 3 ^ 2 := by
  have h : Ideal.Quotient.mk (coverIdeal s) (coverQuadratic s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact sub_eq_zero.mp (by simpa [coverQuadratic, coverVariable] using h)

theorem cover_quartic_relation (s : R) :
    coverVariable s 3 ^ 4 = coverQuarticValue s := by
  have h : Ideal.Quotient.mk (coverIdeal s) (coverQuartic (R := R)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact sub_eq_zero.mp (by simpa [coverQuartic, coverVariable, coverQuarticValue] using h)

def squarePolynomial (s : R) : Polynomial (WeightedPencilRing s) :=
  Polynomial.X ^ 2 - Polynomial.C (finiteChartVariable s 3)

abbrev CoverExtension (s : R) := AdjoinRoot (squarePolynomial s)

def extensionVariable (s : R) (i : Fin 4) : CoverExtension s :=
  algebraMap (WeightedPencilRing s) (CoverExtension s) (finiteChartVariable s i)

def extensionGenerator (s : R) : CoverExtension s :=
  AdjoinRoot.root (squarePolynomial s)

theorem extensionGenerator_sq (s : R) :
    extensionGenerator s ^ 2 = extensionVariable s 3 := by
  have h := AdjoinRoot.eval₂_root (squarePolynomial s)
  simpa [squarePolynomial, extensionGenerator, extensionVariable,
    AdjoinRoot.algebraMap_eq, sub_eq_zero] using h

def toExtensionPolynomial (s : R) :
    MvPolynomial (Fin 4) R →ₐ[R] CoverExtension s :=
  MvPolynomial.aeval ![extensionVariable s 0, extensionVariable s 1,
    extensionVariable s 2, extensionGenerator s]

theorem toExtensionPolynomial_quartic (s : R) :
    toExtensionPolynomial s pencilQuartic =
      algebraMap (WeightedPencilRing s) (CoverExtension s) (finiteChartQuartic s) := by
  simp [toExtensionPolynomial, pencilQuartic, extensionVariable,
    finiteChartQuartic, finiteChartVariable, chartQuotient_C,
    AdjoinRoot.algebraMap_eq', AdjoinRoot.algebraMap_eq]

theorem toExtensionPolynomial_quadratic_zero (s : R) :
    toExtensionPolynomial s (coverQuadratic s) = 0 := by
  have h := congrArg (algebraMap (WeightedPencilRing s) (CoverExtension s))
    (finiteChart_conic_relation s)
  simpa [coverQuadratic, toExtensionPolynomial, extensionGenerator_sq,
    extensionVariable, finiteChartConic, sub_eq_zero,
    AdjoinRoot.algebraMap_eq', AdjoinRoot.algebraMap_eq] using h

theorem toExtensionPolynomial_quartic_zero (s : R) :
    toExtensionPolynomial s (coverQuartic (R := R)) = 0 := by
  have h := congrArg (algebraMap (WeightedPencilRing s) (CoverExtension s))
    (finiteChart_quartic_relation s)
  rw [coverQuartic, map_sub, map_pow, toExtensionPolynomial_quartic]
  simp only [toExtensionPolynomial, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk]
  change extensionGenerator s ^ 4 - _ = 0
  rw [show extensionGenerator s ^ 4 = (extensionGenerator s ^ 2)^2 by ring,
    extensionGenerator_sq]
  exact sub_eq_zero.mpr (by simpa [extensionVariable] using h)

def toExtension (s : R) : CoverCoordinateRing s →ₐ[R] CoverExtension s :=
  Ideal.Quotient.liftₐ (coverIdeal s) (toExtensionPolynomial s) (by
    intro p hp
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hp
    rw [← h, map_add, map_mul, map_mul, toExtensionPolynomial_quadratic_zero,
      toExtensionPolynomial_quartic_zero, mul_zero, mul_zero, add_zero])

def baseToCoverPolynomial (s : R) :
    MvPolynomial (Fin 4) R →ₐ[R] CoverCoordinateRing s :=
  MvPolynomial.aeval ![coverVariable s 0, coverVariable s 1,
    coverVariable s 2, coverVariable s 3 ^ 2]

theorem baseToCoverPolynomial_quartic (s : R) :
    baseToCoverPolynomial s pencilQuartic = coverQuarticValue s := by
  simp [baseToCoverPolynomial, pencilQuartic, coverVariable, coverQuarticValue,
    chartQuotient_C]

def baseToCover (s : R) : WeightedPencilRing s →ₐ[R] CoverCoordinateRing s :=
  Ideal.Quotient.liftₐ (weightedPencilIdeal s) (baseToCoverPolynomial s) (by
    intro p hp
    have hq : baseToCoverPolynomial s (quadraticEquation s) = 0 := by
      simp only [quadraticEquation, map_sub, map_mul, map_pow,
        baseToCoverPolynomial, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      exact sub_eq_zero.mpr (cover_conic_relation s)
    have hf : baseToCoverPolynomial s (quarticEquation (R := R)) = 0 := by
      rw [quarticEquation, map_sub, map_pow, baseToCoverPolynomial_quartic]
      simp only [baseToCoverPolynomial, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.reduceFinMk]
      change (coverVariable s 3 ^ 2)^2 - coverQuarticValue s = 0
      rw [show (coverVariable s 3 ^ 2)^2 = coverVariable s 3 ^ 4 by ring,
        cover_quartic_relation, sub_self]
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hp
    rw [← h, map_add, map_mul, map_mul, hq, hf, mul_zero, mul_zero, add_zero])

@[simp] theorem baseToCover_variable (s : R) (i : Fin 4) :
    baseToCover s (finiteChartVariable s i) =
      if i = 3 then coverVariable s 3 ^ 2 else coverVariable s i := by
  fin_cases i <;> simp [baseToCover, finiteChartVariable, baseToCoverPolynomial]

def fromExtension (s : R) : CoverExtension s →ₐ[R] CoverCoordinateRing s :=
  AdjoinRoot.liftAlgHom (squarePolynomial s) (baseToCover s) (coverVariable s 3) (by
    simp [squarePolynomial])

@[simp] theorem fromExtension_generator (s : R) :
    fromExtension s (extensionGenerator s) = coverVariable s 3 := by
  simp [fromExtension, extensionGenerator]

@[simp] theorem fromExtension_variable (s : R) (i : Fin 4) :
    fromExtension s (extensionVariable s i) =
      if i = 3 then coverVariable s 3 ^ 2 else coverVariable s i := by
  simp [fromExtension, extensionVariable, AdjoinRoot.algebraMap_eq]

@[simp] theorem toExtension_variable (s : R) (i : Fin 4) :
    toExtension s (coverVariable s i) =
      if i = 3 then extensionGenerator s else extensionVariable s i := by
  fin_cases i <;> simp [toExtension, coverVariable, toExtensionPolynomial]

theorem fromExtension_comp_toExtension (s : R) :
    (fromExtension s).comp (toExtension s) = AlgHom.id R (CoverCoordinateRing s) := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change fromExtension s (toExtension s (coverVariable s i)) = coverVariable s i
  fin_cases i <;> simp

theorem toExtension_comp_baseToCover (s : R) :
    (toExtension s).comp (baseToCover s) = AdjoinRoot.ofAlgHom R (squarePolynomial s) := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change toExtension s (baseToCover s (finiteChartVariable s i)) = extensionVariable s i
  fin_cases i <;> simp [extensionGenerator_sq]

theorem toExtension_comp_fromExtension (s : R) :
    (toExtension s).comp (fromExtension s) = AlgHom.id R (CoverExtension s) := by
  apply AdjoinRoot.algHom_ext'
  · ext a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.coe_ofAlgHom]
    rw [show fromExtension s (AdjoinRoot.of (squarePolynomial s) a) = baseToCover s a by
      simp [fromExtension]]
    exact AlgHom.congr_fun (toExtension_comp_baseToCover s) a
  · change toExtension s (fromExtension s (extensionGenerator s)) = extensionGenerator s
    simp

/-- Constructive presentation of the actual z²=w extension as the (2,4)
coordinate quotient, valid over every commutative coefficient ring. -/
def coverPresentationEquiv (s : R) : CoverCoordinateRing s ≃ₐ[R] CoverExtension s :=
  AlgEquiv.ofAlgHom (toExtension s) (fromExtension s)
    (toExtension_comp_fromExtension s) (fromExtension_comp_toExtension s)

end ArithCoh.Parshin.PrymCanonicalCover
