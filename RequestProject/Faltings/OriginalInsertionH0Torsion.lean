import FaltingsOriginalImageGenericRows

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY: the H0 torsion cancellation for the literal original insertion
row. The existing original first row and the actual projective supported
quotient are reused. No vanishing of H0 torsion is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped nonZeroDivisors
local macro "h0TorsionMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- Restriction of the actual H0 inclusion is an isomorphism on actual torsion.
This retains torsion, rather than silently replacing both H0 groups by free ones. -/
def originalInsertionH0TorsionEquiv :
    Submodule.torsion (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 0) ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0) := by
  letI := (h0TorsionMiddle% actualMiddleQ_projective) C E N hN
  let P := originalImageFirstIntegralRow C E N hN
  let t : Submodule.torsion (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 0) →ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0) :=
    (P.i.comp (Submodule.torsion (𝓞 K)
      (HR (baseHom C.f) (twistDown E.ι N) 0)).subtype).codRestrict _ (by
        intro a
        obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a.val).mp a.2
        change (r : 𝓞 K) • a.val = 0 at hr
        apply (Submodule.mem_torsion_iff _).mpr
        refine ⟨r, ?_⟩
        change (r : 𝓞 K) • P.i a.val = 0
        rw [← P.i.map_smul, hr, P.i.map_zero])
  apply LinearEquiv.ofBijective t
  constructor
  · intro a b h
    apply Subtype.ext
    exact P.injective (congrArg Subtype.val h)
  · intro b
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff b.val).mp b.2
    change (r : 𝓞 K) • b.val = 0 at hr
    have hqT : originalImageRestriction C E N b.val ∈
        Submodule.torsion (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0) := by
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      change (r : 𝓞 K) • originalImageRestriction C E N b.val = 0
      rw [← (originalImageRestriction C E N).map_smul, hr,
        (originalImageRestriction C E N).map_zero]
    rw [Module.Flat.torsion_eq_bot] at hqT
    have hq : P.q b.val = 0 := Subtype.ext hqT
    obtain ⟨a, ha⟩ := (P.exact b.val).mp hq
    have ht : a ∈ Submodule.torsion (𝓞 K)
        (HR (baseHom C.f) (twistDown E.ι N) 0) := by
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      change (r : 𝓞 K) • a = 0
      apply P.injective
      rw [P.i.map_smul, ha, hr, P.i.map_zero]
    exact ⟨⟨a, ht⟩, Subtype.ext ha⟩

include hN in
/-- The precise H0 order cancellation used alongside the two H1 orders. -/
theorem originalInsertionH0Torsion_card :
    Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 0)) =
      Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 0)) :=
  Nat.card_congr (originalInsertionH0TorsionEquiv C E N hN).toEquiv

#print axioms originalInsertionH0Torsion_card
end ArithCoh.Faltings.RiemannRochConstruction
