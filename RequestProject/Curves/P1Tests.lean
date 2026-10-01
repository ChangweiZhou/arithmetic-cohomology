module

public import RequestProject.Curves.RelativeCurve
public import RequestProject.Curves.Refinement
public import RequestProject.SheafCohomology.P1SheafArithmetic

/-!
# Round 4C regression tests on `ℙ¹_R`

`ℙ¹` is only a regression test for the general machinery of this round.

1. **Two-chart cover.** `p1Cover R` is the finite affine cover `{U₀, U₁}` (C1-style data, built
   from the Round-3A charts), and `p1Atlas R n` the line-bundle atlas of `O(n)` given by the frames
   `e₀`, `e₁`.  The general theorem (C5) gives `H¹(ℙ¹, O(n)) ≃ Ȟ¹({U₀,U₁}, O(n))`; the transition
   function of the atlas is the Round-3A transition unit (`p1_transition`).
2. **The Round-3B model is a finite free model of the actual Čech complex** (`p1Model R n`), so
   its compact cohomology is the Round-3B `H^i_ar(ℙ¹_R, O(n))` (`p1Model_H1ar`) and agrees,
   canonically, with the compact cohomology of every other model (`p1_recover_previous`).
3. **Three-open refinement** `p1Cover3 R = {U₀, U₁, U₀ ∩ U₁}`, refining the two-chart cover; the
   arithmetic cohomology computed on it agrees canonically with the two-chart model
   (`p1_refined_cover_agrees`).
4. **A line bundle with `H¹ ≠ 0`:** `O(-2)` (`p1_Ominus2_H1_nonzero`), seen through the model.
5. **Finiteness (C7) for `ℙ¹`:** `p1_finite_H0`, `p1_finite_H1`, so the finiteness hypothesis of
   the geometric C8 theorem is discharged for `ℙ¹_R`, `R` finite free over `ℤ`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh ArithCoh.P1Geom ArithCoh.P1Cech

variable (R : Type) [CommRing R]

/-! ### The two-chart cover and the atlas of `O(n)` -/

/-- The opens of the standard cover of `ℙ¹_R`, indexed by `ULift Bool`. -/
def p1Opens : ULift.{0} Bool → (P1Proj R).Opens := fun b => cond b.down (U₀ R) (U₁ R)

/-- **The standard two-chart finite affine cover** `{U₀, U₁}` of `ℙ¹_R`. -/
def p1Cover : FiniteAffineCover (P1Proj R) where
  ι := ULift.{0} Bool
  U := p1Opens R
  isAffine b := by
    rcases b with ⟨_ | _⟩
    · exact isAffineOpen_U₁ R
    · exact isAffineOpen_U₀ R
  covers := by
    apply le_antisymm le_top
    rw [← P1_cover R]
    exact sup_le (le_iSup (p1Opens R) ⟨true⟩) (le_iSup (p1Opens R) ⟨false⟩)

/-- The frame `e₀` of `O(n)` on `U₀` as an `𝒪`-linear trivialisation. -/
def p1Triv₀ (n : ℤ) : ModuleTrivialOn (P1Twist R n) (U₀ R) where
  e _ hW := twoChartSecLeft (twistUnit R n) hW
  res _ _ hW h s := twoChartSecLeft_res (twistUnit R n) hW h s

/-- The frame `e₁` of `O(n)` on `U₁` as an `𝒪`-linear trivialisation. -/
def p1Triv₁ (n : ℤ) : ModuleTrivialOn (P1Twist R n) (U₁ R) where
  e _ hW := twoChartSecRight (twistUnit R n) hW
  res _ _ hW h s := twoChartSecRight_res (twistUnit R n) hW h s

/-- **The line-bundle atlas of `O(n)`** on the two-chart cover. -/
def p1Atlas (n : ℤ) : LineBundleAtlas (P1Twist R n) (p1Cover R)
  | ⟨true⟩ => p1Triv₀ R n
  | ⟨false⟩ => p1Triv₁ R n

/-- **C5 for `ℙ¹`, through the general theorem.** `H¹(ℙ¹_R, O(n)) ≃ Ȟ¹({U₀, U₁}, O(n))`. -/
def p1_cechH1_general (n : ℤ) :
    CechH1 (X := (P1Proj R).toTopCat) (modAb (P1Twist R n)) (p1Cover R).U ≃+
      (twistAb R n).H' 1 ⊤ :=
  cover_cechH1_equiv (p1Cover R) (p1Atlas R n)

/-! ### The Round-3B model as a finite free model of the actual Čech complex -/

variable [Module.Free ℤ R] [Module.Finite ℤ R]

/-- `H⁰(P_n) ≃ H⁰` of the actual Čech complex on `{U₀, U₁}`. -/
def p1ModelE0 (n : ℤ) : Pn0 R n ≃ₗ[ℤ] TwoTermH0 (cechComplex (P1Twist R n) (p1Cover R)) :=
  AddEquiv.toIntLinearEquiv ((((LinearEquiv.ofTop (LinearMap.ker (p1GlobalCohomologyComplex R n))
    (LinearMap.ker_eq_top.2 rfl)).symm.trans (p1GlobalCohomologyComplex_H0 R n)).toAddEquiv).trans
    (cechComplex_H0_sheaf (P1Twist R n) (p1Cover R)).symm)

/-- `H¹(P_n) ≃ H¹` of the actual Čech complex on `{U₀, U₁}`. -/
def p1ModelE1 (n : ℤ) : Pn1 R n ≃ₗ[ℤ] TwoTermH1 (cechComplex (P1Twist R n) (p1Cover R)) :=
  AddEquiv.toIntLinearEquiv ((((Submodule.quotEquivOfEqBot
    (LinearMap.range (p1GlobalCohomologyComplex R n)) (LinearMap.range_eq_bot.2 rfl)).symm.trans
    (p1GlobalCohomologyComplex_H1 R n)).toAddEquiv).trans (cechComplex_H1_sheaf (p1Atlas R n)).symm)

omit [Module.Finite ℤ R] in
lemma p1_exists_quasiIso (n : ℤ) :
    ∃ f : TwoTermHom (p1GlobalD R n) (cechComplex (P1Twist R n) (p1Cover R)), IsQuasiIso f :=
  exists_quasiIso_of_zero_differential _ rfl (p1ModelE0 R n) (p1ModelE1 R n)

/-- **The Round-3B complex `P_n = [R^{(n+1)₊} --0--> R^{(-n-1)₊}]` is a finite free model of the
actual Čech complex of `O(n)` on the two-chart cover.** -/
def p1Model (n : ℤ) : GeomModel (P1Twist R n) (p1Cover R) where
  P0 := Pn0 R n
  P1 := Pn1 R n
  d := p1GlobalD R n
  toC := (p1_exists_quasiIso R n).choose
  quasiIso := (p1_exists_quasiIso R n).choose_spec

/-- **Regression 1.** The arithmetic cohomology computed from `p1Model` is the Round-3B
`H¹_ar(ℙ¹_R, O(n))` (and likewise in degrees 0 and 2). -/
theorem p1Model_Har (n : ℤ) :
    H0arGeom (p1Model R n) = H0ar R n ∧ H1arGeom (p1Model R n) = H1ar R n ∧
      H2arGeom (p1Model R n) = H2ar R n :=
  ⟨rfl, rfl, rfl⟩

/-! ### The transition function of the atlas -/

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- **C6 for `ℙ¹`.** The transition function `g₀₁ = e₀(e₁⁻¹(1))` of the atlas of `O(n)` is the
Round-3A transition unit on `U₀ ∩ U₁` (the unit `e₁ = u · e₀` defining `O(n)`). -/
theorem p1_transition (n : ℤ) :
    (transitionCocycle (p1Atlas R n)).g ⟨true⟩ ⟨false⟩ =
      resO (le_refl (U₀ R ⊓ U₁ R)) (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) := by
  simp [transitionCocycle, transFn, p1Atlas, p1Triv₀, p1Triv₁, twoChartSecLeft, twoChartSecRight,
    resO_resO]
  rfl

/-! ### A three-open refinement -/

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- The opens `U₀, U₁, U₀ ∩ U₁`. -/
def p1Opens3 : ULift.{0} (Fin 3) → (P1Proj R).Opens
  | ⟨0⟩ => U₀ R
  | ⟨1⟩ => U₁ R
  | ⟨2⟩ => U₀ R ⊓ U₁ R

/-- **A three-open finite affine cover** `{U₀, U₁, U₀ ∩ U₁}` of `ℙ¹_R`, refining `{U₀, U₁}`. -/
def p1Cover3 : FiniteAffineCover (P1Proj R) where
  ι := ULift.{0} (Fin 3)
  U := p1Opens3 R
  isAffine
    | ⟨0⟩ => isAffineOpen_U₀ R
    | ⟨1⟩ => isAffineOpen_U₁ R
    | ⟨2⟩ => isAffineOpen_U₀₁ R
  covers := by
    apply le_antisymm le_top
    rw [← P1_cover R]
    exact sup_le (le_iSup (p1Opens3 R) ⟨0⟩) (le_iSup (p1Opens3 R) ⟨1⟩)

/-- The atlas of `O(n)` on the three-open cover. -/
def p1Atlas3 (n : ℤ) : LineBundleAtlas (P1Twist R n) (p1Cover3 R)
  | ⟨0⟩ => p1Triv₀ R n
  | ⟨1⟩ => p1Triv₁ R n
  | ⟨2⟩ => (p1Triv₀ R n).mono inf_le_left

/-- The refinement map `{U₀, U₁, U₀₁} → {U₀, U₁}`. -/
def p1Refine : (p1Cover3 R).ι → (p1Cover R).ι
  | ⟨0⟩ => ⟨true⟩
  | ⟨1⟩ => ⟨false⟩
  | ⟨2⟩ => ⟨true⟩

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
lemma p1Refine_le : ∀ j, (p1Cover3 R).U j ≤ (p1Cover R).U (p1Refine R j)
  | ⟨0⟩ => le_rfl
  | ⟨1⟩ => le_rfl
  | ⟨2⟩ => inf_le_left

/-- The Round-3B model, transported to the three-open cover. -/
def p1Model3 (n : ℤ) : GeomModel (P1Twist R n) (p1Cover3 R) :=
  GeomModel.refine (p1Refine R) (p1Refine_le R) (p1Atlas R n) (p1Atlas3 R n) (p1Model R n)

/-- **Regression 2 (refined cover).** The refinement chain map from the two-chart Čech complex to
the three-open Čech complex is a quasi-isomorphism; the arithmetic cohomology computed on the
three-open cover is the two-chart (Round-3B) one; and it agrees canonically with that of every
finite free model on the three-open cover. -/
theorem p1_refined_cover_agrees (n : ℤ) (M' : GeomModel (P1Twist R n) (p1Cover3 R)) :
    IsQuasiIso (cechRefine (L := P1Twist R n) (p1Refine R) (p1Refine_le R)) ∧
    H1arGeom (p1Model3 R n) = H1ar R n ∧
    (Function.Bijective (FiniteFreeModel.cmpEquiv0 (p1Model3 R n) M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv1 (p1Model3 R n) M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv2 (p1Model3 R n) M')) :=
  ⟨cover_refine_isQuasiIso _ _ (p1Atlas R n) (p1Atlas3 R n), rfl,
    arithCohomology_refine_independent _ _ (p1Atlas R n) (p1Atlas3 R n) (p1Model R n) M'⟩

/-! ### Regression 1: recovering previous rounds -/

/-- **Regression 1.** For every finite free model `M` of the actual Čech complex of `O(n)` on the
two-chart cover, `H^i_cmp(M)` is canonically the Round-3B `H^i_ar(ℙ¹_R, O(n))`. -/
theorem p1_recover_previous (n : ℤ) (M : GeomModel (P1Twist R n) (p1Cover R)) :
    ∃ e1 : H1arGeom M ≃ₗ[ℤ] H1ar R n, ∃ e2 : H2arGeom M ≃ₗ[ℤ] H2ar R n,
      ∃ e0 : H0arGeom M ≃ₗ[ℤ] H0ar R n,
      e1 = FiniteFreeModel.cmpEquiv1 M (p1Model R n) ∧
      e2 = FiniteFreeModel.cmpEquiv2 M (p1Model R n) ∧
      e0 = FiniteFreeModel.cmpEquiv0 M (p1Model R n) :=
  ⟨_, _, _, rfl, rfl, rfl⟩

/-! ### Finiteness (C7) for `ℙ¹` -/

omit [Module.Free ℤ R] in
/-- **C7 for `ℙ¹_R`**: `H⁰(ℙ¹_R, O(n))` is a finitely generated abelian group. -/
theorem p1_finite_H0 (n : ℤ) : Module.Finite ℤ ((modAb (P1Twist R n)).H' 0 ⊤) :=
  Module.Finite.equiv (P1Twist_sheafH0_free R n).symm.toIntLinearEquiv

omit [Module.Free ℤ R] in
/-- **C7 for `ℙ¹_R`**: `H¹(ℙ¹_R, O(n))` is a finitely generated abelian group. -/
theorem p1_finite_H1 (n : ℤ) : Module.Finite ℤ ((modAb (P1Twist R n)).H' 1 ⊤) :=
  Module.Finite.equiv (P1Twist_sheafH1_free R n).symm.toIntLinearEquiv

/-! ### A line bundle with nonzero `H¹` -/

omit [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- **Regression 4.** `H¹(ℙ¹_R, O(-2)) ≠ 0` (actual sheaf cohomology), and the degree-one cokernel
of every finite free model of `O(-2)` is nonzero. -/
theorem p1_Ominus2_H1_nonzero [Nontrivial R] (M : GeomModel (P1Twist R (-2)) (p1Cover R)) :
    Nontrivial ((modAb (P1Twist R (-2))).H' 1 ⊤) ∧ Nontrivial (TwoTermH1 M.d) := by
  have h1 : Nontrivial (Fin (P1Cech.h1rank (-2)) → R) := by
    have : P1Cech.h1rank (-2) = 1 := by decide
    rw [this]; infer_instance
  have hH : Nontrivial ((modAb (P1Twist R (-2))).H' 1 ⊤) :=
    (P1Twist_sheafH1_free R (-2)).toEquiv.nontrivial
  exact ⟨hH, (geomModel_H1_equiv (p1Atlas R (-2)) M).toEquiv.nontrivial⟩

end ArithCoh.Curves

/-! ### Regression 5: torsion is retained by finite free models (algebraic example) -/

namespace ArithCoh

/-- **Torsion retention.** For the complex `ℤ --2--> ℤ` (cokernel `ℤ/2`), every finite free model
has a nonzero `2`-torsion class in `H¹ = coker(P⁰ → P¹)`, and a model exists.  This is an
algebraic example, not a geometric one: on the geometric test cases above `H¹` is free. -/
theorem finiteFreeModel_retains_torsion :
    Nonempty (FiniteFreeModel ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
    ∀ M : FiniteFreeModel ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ),
      ∃ x : TwoTermH1 M.d, x ≠ 0 ∧ (2 : ℤ) • x = 0 := by
  set δ : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  have hker : LinearMap.ker δ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b h
    simp only [δ, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h
    omega
  have y_ne : (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ LinearMap.range δ) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨a, ha⟩
    simp only [δ, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at ha
    omega
  have y_two : (2 : ℤ) • (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ LinearMap.range δ) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by simp [δ]⟩
  refine ⟨exists_finiteFreeModel ?_ ?_ inferInstance, fun M => ?_⟩
  · rw [hker]; infer_instance
  · rw [hker]; infer_instance
  · obtain ⟨x, hx⟩ := M.quasiIso.2.2 (Submodule.Quotient.mk 1)
    refine ⟨x, fun h => y_ne (by rw [← hx, h, map_zero]), M.quasiIso.2.1 ?_⟩
    rw [map_zsmul, hx, y_two, map_zero]

end ArithCoh
