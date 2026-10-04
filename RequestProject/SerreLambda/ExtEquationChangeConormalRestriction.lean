module

public import RequestProject.SerreLambda.DualConormalFrame

/-!
# Actual conormal and dual-determinant restriction

The conormal map is literally Ideal.mapCotangent. Its action on equation
classes determines the coordinates after coefficient change. The dual map is
certified on every wedge, rather than merely identified as a rank-one map.
No flatness is needed for these algebraic maps; regularity of the image family
is supplied by flatness in the localization consumer.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

variable {B S : Type*} [CommRing B] [CommRing S] {n : ℕ}

/-- Coefficient change sends the actual equation ideal into the image ideal. -/
theorem equationIdealCoeff_le (ρ : B →+* S) (f : Fin n → B) :
    familyIdeal f ≤ (familyIdeal (ρ ∘ f)).comap ρ := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The actual quotient-ring map induced by coefficient change. -/
def equationQuotientCoeffMap (ρ : B →+* S) (f : Fin n → B) :
    (B ⧸ familyIdeal f) →+* (S ⧸ familyIdeal (ρ ∘ f)) :=
  Ideal.Quotient.lift (familyIdeal f)
    ((Ideal.Quotient.mk (familyIdeal (ρ ∘ f))).comp ρ)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (equationIdealCoeff_le ρ f hx))

@[simp] theorem equationQuotientCoeffMap_mk (ρ : B →+* S) (f : Fin n → B) (b : B) :
    equationQuotientCoeffMap ρ f (Ideal.Quotient.mk (familyIdeal f) b) =
      Ideal.Quotient.mk (familyIdeal (ρ ∘ f)) (ρ b) := rfl

/-- The genuine map of conormal modules, semilinear over the quotient map. -/
def equationConormalCoeffMap (ρ : B →+* S) (f : Fin n → B) :
    (familyIdeal f).Cotangent →ₛₗ[equationQuotientCoeffMap ρ f]
      (familyIdeal (ρ ∘ f)).Cotangent := by
  letI := ρ.toAlgebra
  let c := Ideal.mapCotangent (familyIdeal f) (familyIdeal (ρ ∘ f))
    (Algebra.ofId B S) (equationIdealCoeff_le ρ f)
  refine { toFun := c, map_add' := c.map_add, map_smul' := ?_ }
  intro r x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  change c (r • x) = r • c x
  exact c.map_smul r x

/-- The underlying map is exactly Mathlib's map on I/I². -/
theorem equationConormalCoeffMap_eq_mapCotangent (ρ : B →+* S) (f : Fin n → B) :
    letI := ρ.toAlgebra
    ⇑(equationConormalCoeffMap ρ f) =
      ⇑(Ideal.mapCotangent (familyIdeal f) (familyIdeal (ρ ∘ f))
        (Algebra.ofId B S) (equationIdealCoeff_le ρ f)) := rfl

/-- Literal equation-class compatibility, with no basis choice. -/
@[simp] theorem equationConormalCoeffMap_familyClass (ρ : B →+* S)
    (f : Fin n → B) (i : Fin n) :
    equationConormalCoeffMap ρ f (familyClass f i) = familyClass (ρ ∘ f) i := rfl

/-- The actual conormal map sends the actual ordered equation basis to its
coefficient-changed equation basis. -/
@[simp] theorem equationConormalCoeffMap_basis (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) (i : Fin n) :
    equationConormalCoeffMap ρ f (regularConormalBasis f hf i) =
      regularConormalBasis (ρ ∘ f) hg i := by
  simp only [regularConormalBasis, Module.Basis.mk_apply,
    equationConormalCoeffMap_familyClass]

/-- Every conormal coordinate changes by the canonical quotient-ring map. -/
theorem equationConormalCoeffMap_repr (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f))
    (x : (familyIdeal f).Cotangent) (i : Fin n) :
    (regularConormalBasis (ρ ∘ f) hg).repr (equationConormalCoeffMap ρ f x) i =
      equationQuotientCoeffMap ρ f ((regularConormalBasis f hf).repr x i) := by
  classical
  have hx : equationConormalCoeffMap ρ f x =
      ∑ j, equationQuotientCoeffMap ρ f ((regularConormalBasis f hf).repr x j) •
        regularConormalBasis (ρ ∘ f) hg j := by
    conv_lhs => rw [← (regularConormalBasis f hf).sum_repr x]
    simp only [map_sum, LinearMap.map_smulₛₗ, equationConormalCoeffMap_basis ρ f hf hg]
  rw [hx]
  exact congrFun ((regularConormalBasis (ρ ∘ f) hg).repr_sum_self
    (fun j => equationQuotientCoeffMap ρ f ((regularConormalBasis f hf).repr x j))) i

/-- Determinants of arbitrary conormal tuples commute with the actual map. -/
theorem equationConormalCoeffMap_det (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f))
    (v : Fin n → (familyIdeal f).Cotangent) :
    (regularConormalBasis (ρ ∘ f) hg).det (fun i => equationConormalCoeffMap ρ f (v i)) =
      equationQuotientCoeffMap ρ f ((regularConormalBasis f hf).det v) := by
  classical
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (regularConormalBasis (ρ ∘ f) hg).toMatrix
        (fun i => equationConormalCoeffMap ρ f (v i)) =
      ((regularConormalBasis f hf).toMatrix v).map (equationQuotientCoeffMap ρ f) := by
    ext i j
    exact equationConormalCoeffMap_repr ρ f hf hg (v j) i
  rw [hm]
  simpa only [RingHom.mapMatrix_apply] using
    ((equationQuotientCoeffMap ρ f).map_det ((regularConormalBasis f hf).toMatrix v)).symm

/-- Coefficient change on actual dual conormal determinants. Its intrinsic
wedge-evaluation compatibility is established below for every conormal tuple. -/
def equationConormalDualCoeffMap (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) :
    Module.Dual (B ⧸ familyIdeal f) (⋀[B ⧸ familyIdeal f]^n (familyIdeal f).Cotangent)
      →ₛₗ[equationQuotientCoeffMap ρ f]
    Module.Dual (S ⧸ familyIdeal (ρ ∘ f))
      (⋀[S ⧸ familyIdeal (ρ ∘ f)]^n (familyIdeal (ρ ∘ f)).Cotangent) :=
  ((dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)).symm.toLinearMap).comp
    ((equationQuotientCoeffMap ρ f).toSemilinearMap.comp
      (dualDeterminantFrame (regularConormalBasis f hf)).toLinearMap)

/-- Normalized actual dual generators are preserved in their equation order. -/
@[simp] theorem equationConormalDualCoeffMap_generator (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) :
    equationConormalDualCoeffMap ρ f hf hg
        (normalizedDualGenerator (regularConormalBasis f hf)) =
      normalizedDualGenerator (regularConormalBasis (ρ ∘ f) hg) := by
  simp [equationConormalDualCoeffMap, normalizedDualGenerator]

/-- The actual dual restriction has the correct value on every wedge of
images under Ideal.mapCotangent. This verifies the induced dual map itself,
not merely its value on a chosen top generator. -/
theorem equationConormalDualCoeffMap_wedge (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f))
    (φ : Module.Dual (B ⧸ familyIdeal f)
      (⋀[B ⧸ familyIdeal f]^n (familyIdeal f).Cotangent))
    (v : Fin n → (familyIdeal f).Cotangent) :
    equationConormalDualCoeffMap ρ f hf hg φ
      (exteriorPower.ιMulti (S ⧸ familyIdeal (ρ ∘ f)) n
        (fun i => equationConormalCoeffMap ρ f (v i))) =
      equationQuotientCoeffMap ρ f
        (φ (exteriorPower.ιMulti (B ⧸ familyIdeal f) n v)) := by
  rw [determinantFrame_evaluation (regularConormalBasis (ρ ∘ f) hg),
    determinantFrame_evaluation (regularConormalBasis f hf),
    determinantFrame_ιMulti, determinantFrame_ιMulti,
    equationConormalCoeffMap_det ρ f hf hg v, map_mul]
  change dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)
      ((dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)).symm
        (equationQuotientCoeffMap ρ f (dualDeterminantFrame (regularConormalBasis f hf) φ))) * _ = _
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.SerreLambda.ExtEquationChange
