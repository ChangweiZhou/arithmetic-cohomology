import FaltingsRROriginalPointCrossChartCone
import FaltingsRREquationResolutionScalarExtension
import RequestProject.SerreLambda.RegularSequenceTopHom

/-! SOURCE ONLY / UNCOMPILED. The actual cross-chart κ/H is followed by the
actual target-point germ. A unit among the original point equations makes
EVERY top point cochain a boundary, hence its SAME κ/H pullback has zero
extMk. No regular local point presentation or replacement resolution is used.
The geometric off-diagonal separator is a separate input to the last theorem,
not an assertion that diagonal normalization proves support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical TensorProduct
local macro "crossStalk36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "N" => C.dimension
local notation "T" => (crossStalk36% originalPointAffineRing) C
local notation "B[" t "]" => (crossStalk36% originalPointAmbientStalk) C E σ t
local notation "θ[" t "]" => (crossStalk36% originalPointStalkScalar) C E σ t
local notation "FS[" t "]" => ModuleCat.extendScalars θ[t]
local notation "RC[" t "]" => (crossStalk36% originalPointStalkConeResolution) C E σ t

/-- The SAME homogeneous point equations, normalized on t's chart and then
mapped to t's ambient stalk. Xi_j is not assumed to be a unit. -/
def originalPointCrossStalkEquations (j t : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin N → B[t] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  fun r => θ[t] (originalPointCrossAffineEquations C E σ j t r)

/-- The actual target germ of the original κ/H map, with the canonical
recursive tensor-distribution isomorphism, not a chosen comparison lift. -/
def originalPointCrossStalkConeKappa (j t : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RC[t].complex ⟶ equationChainComplex (originalPointCrossStalkEquations C E σ j t) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((FS[t]).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (originalPointCrossAffineConeKappa C E σ j t) ≫
    (equationChainScalarIso θ[t] (originalPointCrossAffineEquations C E σ j t)).hom

/-- Any actual singleton top cochain may be used here. Off-diagonal vanishing
is independent of its coefficient and of its original singleton orientation. -/
def originalPointCrossStalkConeTopHom (j t : J)
    (ψ : EquationHomTerm B[t] N N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RC[t].complex.X N ⟶ ModuleCat.of B[t] B[t] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointCrossStalkConeKappa C E σ j t).f N ≫ ModuleCat.ofHom ψ

theorem originalPointCrossStalkConeTopHom_closed (j t : J)
    (ψ : EquationHomTerm B[t] N N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    RC[t].complex.d (N+1) N ≫ originalPointCrossStalkConeTopHom C E σ j t ψ = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointCrossStalkConeTopHom,← Category.assoc,
    ← (originalPointCrossStalkConeKappa C E σ j t).comm,Category.assoc]
  have hz : (equationChainComplex (originalPointCrossStalkEquations C E σ j t)).d
      (N+1) N ≫ ModuleCat.ofHom ψ = 0 := by
    letI := equationTerm_subsingleton B[t] N (N+1) (Nat.lt_succ_self N)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0]
    simp
  rw [hz,comp_zero]

def originalPointCrossStalkConeTopExt (j t : J)
    (ψ : EquationHomTerm B[t] N N) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  RC[t].extMk (originalPointCrossStalkConeTopHom C E σ j t ψ) (N+1) rfl
    (originalPointCrossStalkConeTopHom_closed C E σ j t ψ)

/-- Existing top-Hom ideal calculation, used only for this point-K stalk.
There is deliberately no regularity premise: an equation which is a unit
already makes the whole point quotient and every top Hom class zero. -/
private theorem crossTopPrimitive {B : Type} [CommRing B] (n : ℕ) (hn : 0 < n)
    (f : Fin n → B) (hf : ∃ r, IsUnit (f r)) (ψ : EquationHomTerm B n n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ u : (equationChainComplex f).X (n-1) ⟶ ModuleCat.of B B,
      (equationChainComplex f).d n (n-1) ≫ u = ModuleCat.ofHom ψ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  cases n with
  | zero => omega
  | succ n =>
    have hI : Ideal.span (Set.range f) = ⊤ := by
      rcases hf with ⟨r,u,hu⟩
      apply Ideal.eq_top_iff_one.mpr
      have hmem : (u : B) ∈ Ideal.span (Set.range f) := by
        rw [hu]
        exact Ideal.subset_span ⟨r,rfl⟩
      simpa using (Ideal.span (Set.range f)).mul_mem_left (↑(u⁻¹) : B) hmem
    obtain ⟨u,hu⟩ := (equationTopCoboundary_mem_iff f
      (equationTopHomEquiv B (n+1) ψ)).mpr (by rw [hI]; trivial)
    have hd : equationHomDifferential f n u = ψ :=
      (equationTopHomEquiv B (n+1)).injective hu
    refine ⟨ModuleCat.ofHom u, ?_⟩
    simpa only [Nat.add_sub_cancel,equationChainComplex_d] using
      congrArg (fun z => ModuleCat.ofHom z) hd

/-- This is the SAME local raw-cone class, not a class selected to have zero
trace. Its primitive is the original κ/H map applied to an actual point-K
primitive. The retained raw cone differential and all its signs are unchanged. -/
theorem originalPointCrossStalkConeTopExt_eq_zero_of_unit (j t : J)
    (hunit : ∃ r, IsUnit (originalPointCrossStalkEquations C E σ j t r))
    (ψ : EquationHomTerm B[t] N N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossStalkConeTopExt C E σ j t ψ = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hN : 0 < N := by have h := C.codimension_add_one; omega
  obtain ⟨u,hu⟩ := crossTopPrimitive N hN
    (originalPointCrossStalkEquations C E σ j t) hunit ψ
  apply (RC[t].extMk_eq_zero_iff _ (N+1) rfl
    (originalPointCrossStalkConeTopHom_closed C E σ j t ψ)
    (N-1) (by omega)).mpr
  refine ⟨(originalPointCrossStalkConeKappa C E σ j t).f (N-1) ≫ u, ?_⟩
  rw [← Category.assoc,← (originalPointCrossStalkConeKappa C E σ j t).comm,
    Category.assoc,hu]
  rfl

/-- Pure substitution on the TARGET chart, valid even if the source chart
coordinate vanishes there. No Laurent specialization is involved. -/
private theorem crossDehom_evaluation (t : J)
    (p : (crossStalk36% originalPointCoefficientRing) C) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (MvPolynomial.aeval ((crossStalk36% originalPointCoordinates) C E σ t))
      ((crossStalk36% originalPointAffineDehom) C E σ t p) =
    MvPolynomial.eval ((crossStalk36% originalPointHomogeneousCoordinates) C E σ t) p := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h : (MvPolynomial.aeval
      ((crossStalk36% originalPointCoordinates) C E σ t)).toRingHom.comp
      ((crossStalk36% originalPointAffineDehom) C E σ t) =
      MvPolynomial.eval ((crossStalk36% originalPointHomogeneousCoordinates) C E σ t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [crossStalk36% originalPointAffineDehom]
    · intro v
      refine Fin.succAboveCases ((crossStalk36% originalPointChart) C E σ t) ?_
        (fun r => ?_) v <;>
        simp [crossStalk36% originalPointAffineDehom,
          crossStalk36% originalPointHomogeneousCoordinates]
  exact RingHom.congr_fun h p

/-- The original target-point quotient calculation detects units in its
actual stalk. This avoids silently identifying chart evaluation and germ
maps, and uses the SAME retained point ideal. -/
private theorem crossStalk_unit_of_affine_eval_ne (t : J) (p : T)
    (hp : (MvPolynomial.aeval ((crossStalk36% originalPointCoordinates) C E σ t)) p ≠ 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsUnit (θ[t] p) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v := (MvPolynomial.aeval ((crossStalk36% originalPointCoordinates) C E σ t)) p
  let I := (crossStalk36% originalPointAffineIdeal) C E σ t
  let m := IsLocalRing.maximalIdeal B[t]
  have hd : p - MvPolynomial.C v ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,(crossStalk36% originalPointAffineQuotient_eval) C E σ t p,sub_self]
  have hdm : θ[t] (p - MvPolynomial.C v) ∈ m := by
    rw [← (crossStalk36% originalPointStalkLinearIdeal_maximal) C E σ t]
    exact Ideal.mem_map_of_mem θ[t] hd
  have hv : IsUnit (θ[t] (MvPolynomial.C v)) :=
    ((isUnit_iff_ne_zero.mpr hp).map MvPolynomial.C).map θ[t]
  by_contra hn
  have hpm : θ[t] p ∈ m := IsLocalRing.mem_maximalIdeal.mpr hn
  have hvm : θ[t] (MvPolynomial.C v) ∈ m := by
    have hsub := m.sub_mem hpm hdm
    simpa only [map_sub,sub_sub_cancel] using hsub
  exact (IsLocalRing.mem_maximalIdeal.mp hvm) hv

/-- One nonzero ORIGINAL homogeneous point equation at t is exactly the
unit needed for the original point-K top coboundary. -/
theorem originalPointCrossStalkEquations_isUnit_of_eval_ne (j t : J) (r : Fin N)
    (h : MvPolynomial.eval
      ((crossStalk36% originalPointHomogeneousCoordinates) C E σ t)
      ((crossStalk36% originalPointEquations) C E σ j r) ≠ 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsUnit (originalPointCrossStalkEquations C E σ j t r) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply crossStalk_unit_of_affine_eval_ne C E σ t
  rwa [originalPointCrossAffineEquations,Function.comp_apply,crossDehom_evaluation]

/-- The local κ/H class vanishes as soon as the original homogeneous point
ideal is separated from the evaluation point. The actual off-diagonal
geometric theorem supplies that separation independently of normalization. -/
theorem originalPointCrossStalkConeTopExt_eq_zero_of_equation_eval
    (j t : J)
    (h : ∃ r, MvPolynomial.eval
      ((crossStalk36% originalPointHomogeneousCoordinates) C E σ t)
      ((crossStalk36% originalPointEquations) C E σ j r) ≠ 0)
    (ψ : EquationHomTerm B[t] N N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossStalkConeTopExt C E σ j t ψ = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply originalPointCrossStalkConeTopExt_eq_zero_of_unit
  obtain ⟨r,hr⟩ := h
  exact ⟨r,originalPointCrossStalkEquations_isUnit_of_eval_ne C E σ j t r hr⟩

end ArithCoh.Faltings.RRPointOriginalApplication
