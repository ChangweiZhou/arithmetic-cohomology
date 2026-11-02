module

public import RequestProject.PNSerreDuality.S3BAffineSectionCoordinates

/-!
# Actual section Hom for finite sums of twists

Over a subopen of a standard chart, the sum of the genuine twist multiplication maps
identifies the sections of the complementary twist sum with all linear maps into a twist.
The map is defined using actual summand projections, and its evaluation and restriction
laws are literal equalities of sections.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (n : A → ℤ) (k : ℤ)

/-- The actual evaluation pairing, defined by twist multiplication and summand projections. -/
def twistSumSectionPairing (V : (space R N).Opens) :
    Γ(twistSum R N (fun b => k - n b), V) →ₗ[Γ(space R N, V)]
      Γ(twistSum R N n, V) →ₗ[Γ(space R N, V)] Γ(PNTwist R N k, V) :=
  LinearMap.mk₂ _
    (fun y x => ∑ b, PNTwist_mul R N (sub_add_cancel k (n b)) V
      ((twistSumπ R N (fun b => k - n b) b).app V y)
      ((twistSumπ R N n b).app V x))
    (fun y y' x => by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r y x => by
      simp only [Scheme.Modules.Hom.app_smul, map_smul, LinearMap.smul_apply,
        Finset.smul_sum])
    (fun y x x' => by
      simp only [map_add, Finset.sum_add_distrib])
    (fun r y x => by
      simp only [Scheme.Modules.Hom.app_smul, map_smul, Finset.smul_sum])

@[simp] theorem twistSumSectionPairing_apply (V : (space R N).Opens)
    (y : Γ(twistSum R N (fun b => k - n b), V)) (x : Γ(twistSum R N n, V)) :
    twistSumSectionPairing n k V y x =
      ∑ b, PNTwist_mul R N (sub_add_cancel k (n b)) V
        ((twistSumπ R N (fun b => k - n b) b).app V y)
        ((twistSumπ R N n b).app V x) := rfl

/-- Evaluation in the actual standard-chart frame is the finite coordinate pairing. -/
theorem twistCoord_twistSumSectionPairing (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b => k - n b), V)) (x : Γ(twistSum R N n, V)) :
    twistCoord k a hV (twistSumSectionPairing n k V y x) =
      ∑ b, twistCoord (k - n b) a hV
        ((twistSumπ R N (fun b => k - n b) b).app V y) *
        twistCoord (n b) a hV ((twistSumπ R N n b).app V x) := by
  rw [twistSumSectionPairing_apply, map_sum]
  exact Finset.sum_congr rfl (fun b _ => twistChartSections_mul R N _ a hV _ _)

/-- The actual pairing commutes with genuine sheaf restrictions on both inputs. -/
theorem twistSumSectionPairing_res {U V : (space R N).Opens} (h : V ≤ U)
    (y : Γ(twistSum R N (fun b => k - n b), U)) (x : Γ(twistSum R N n, U)) :
    (PNTwist R N k).presheaf.map (homOfLE h).op (twistSumSectionPairing n k U y x) =
      twistSumSectionPairing n k V
        ((twistSum R N (fun b => k - n b)).presheaf.map (homOfLE h).op y)
        ((twistSum R N n).presheaf.map (homOfLE h).op x) := by
  simp only [twistSumSectionPairing_apply, map_sum]
  exact Finset.sum_congr rfl (fun b _ => by
    rw [PNTwist_mul_res, modules_app_res, modules_app_res])

private def twistSumCoordinateHomEquiv (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a) :
    Γ(twistSum R N (fun b => k - n b), V) ≃ₗ[Γ(space R N, V)]
      (Γ(twistSum R N n, V) →ₗ[Γ(space R N, V)] Γ(PNTwist R N k, V)) :=
  ((twistSumSectionEquiv (fun b => k - n b) V a hV).trans
      (LinearEquiv.piRing Γ(space R N, V) Γ(space R N, V) A Γ(space R N, V)).symm).trans
    (LinearEquiv.arrowCongr (twistSumSectionEquiv n V a hV).symm
      (twistCoord k a hV).symm)

private theorem twistSumCoordinateHomEquiv_coord (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b => k - n b), V)) (x : Γ(twistSum R N n, V)) :
    twistCoord k a hV (twistSumCoordinateHomEquiv n k a hV y x) =
      ∑ b, twistCoord (k - n b) a hV
        ((twistSumπ R N (fun b => k - n b) b).app V y) *
        twistCoord (n b) a hV ((twistSumπ R N n b).app V x) := by
  simp only [twistSumCoordinateHomEquiv, LinearEquiv.trans_apply,
    LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, LinearEquiv.piRing_symm_apply,
    twistSumSectionEquiv_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Actual sections of the complementary twist sum give every section-linear Hom. -/
def twistSumSectionHomEquiv (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a) :
    Γ(twistSum R N (fun b => k - n b), V) ≃ₗ[Γ(space R N, V)]
      (Γ(twistSum R N n, V) →ₗ[Γ(space R N, V)] Γ(PNTwist R N k, V)) :=
  LinearEquiv.ofBijective (twistSumSectionPairing n k V) (by
    have heq : ∀ y, twistSumSectionPairing n k V y =
        twistSumCoordinateHomEquiv n k a hV y := by
      intro y
      apply LinearMap.ext
      intro x
      apply (twistCoord k a hV).injective
      rw [twistCoord_twistSumSectionPairing, twistSumCoordinateHomEquiv_coord]
    constructor
    · intro y y' h
      apply (twistSumCoordinateHomEquiv n k a hV).injective
      rw [← heq, ← heq]
      exact h
    · intro f
      obtain ⟨y, hy⟩ := (twistSumCoordinateHomEquiv n k a hV).surjective f
      exact ⟨y, (heq y).trans hy⟩)

/-- The comparison is certified by literal evaluation using `PNTwist_mul`. -/
theorem twistSumSectionHomEquiv_apply (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b => k - n b), V)) (x : Γ(twistSum R N n, V)) :
    twistSumSectionHomEquiv n k a hV y x =
      ∑ b, PNTwist_mul R N (sub_add_cancel k (n b)) V
        ((twistSumπ R N (fun b => k - n b) b).app V y)
        ((twistSumπ R N n b).app V x) := rfl

/-- Coordinate evaluation of the actual section-Hom comparison. -/
theorem twistCoord_twistSumSectionHomEquiv (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b => k - n b), V)) (x : Γ(twistSum R N n, V)) :
    twistCoord k a hV (twistSumSectionHomEquiv n k a hV y x) =
      ∑ b, twistCoord (k - n b) a hV
        ((twistSumπ R N (fun b => k - n b) b).app V y) *
        twistCoord (n b) a hV ((twistSumπ R N n b).app V x) :=
  twistCoord_twistSumSectionPairing n k a hV y x

/-- Restriction compatibility for the actual section-Hom comparison. -/
theorem twistSumSectionHomEquiv_res (a : Fin (N + 1))
    {U V : (space R N).Opens} (hU : U ≤ stdOpen R N a) (h : V ≤ U)
    (y : Γ(twistSum R N (fun b => k - n b), U)) (x : Γ(twistSum R N n, U)) :
    (PNTwist R N k).presheaf.map (homOfLE h).op
        (twistSumSectionHomEquiv n k a hU y x) =
      twistSumSectionHomEquiv n k a (h.trans hU)
        ((twistSum R N (fun b => k - n b)).presheaf.map (homOfLE h).op y)
        ((twistSum R N n).presheaf.map (homOfLE h).op x) :=
  twistSumSectionPairing_res n k h y x

end ArithCoh.PNSerre
