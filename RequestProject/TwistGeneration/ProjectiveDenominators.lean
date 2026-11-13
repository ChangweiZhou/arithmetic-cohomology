module

public import RequestProject.TwistGeneration.FiniteDenominatorGluing
public import RequestProject.TwistGeneration.CoordinateBasicOpen
public import RequestProject.TwistGeneration.AffineDenominators
public import RequestProject.TwistGeneration.ProjectiveDenominatorsCore

/-! Constructive projective denominator clearing for a genuine quasicoherent
module sheaf on the one canonical projective space. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective
namespace ArithCoh.TwistGeneration
universe u

/-- Use an actual affine localization to extend a section from an intersection,
with the resulting identity on every smaller open. -/
private theorem affine_lift_intersection {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (hf : X.basicOpen f = U ⊓ V) (s : Γ(F, V)) :
    ∃ (n : ℕ) (t : Γ(F, U)),
      ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V),
        resM F hWU t = (resO hWU f) ^ n • resM F hWV s := by
  have hbV : X.basicOpen f ≤ V := hf.le.trans inf_le_right
  obtain ⟨n, t, ht⟩ := affine_exists_pow_smul_lift F hU f (resM F hbV s)
  change resM F (X.basicOpen_le f) t =
    resO (X.basicOpen_le f) (f ^ n) • resM F hbV s at ht
  refine ⟨n, t, fun W hWU hWV => ?_⟩
  have hWb : W ≤ X.basicOpen f := (le_inf hWU hWV).trans hf.ge
  have hh := congrArg (resM F hWb) ht
  simpa only [resM_resM, resM_smul, resR_eq_resO, resO_resO, map_pow] using hh

/-- A genuine local equality on the coordinate intersection is killed by a
power of its actual defining function. -/
private theorem affine_kill_intersection {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (hf : X.basicOpen f = U ⊓ V) (t : Γ(F, U))
    (ht : ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V), resM F hWU t = 0) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  apply affine_exists_pow_smul_eq_zero F hU f t
  exact ht (X.basicOpen f) (X.basicOpen_le f) (hf.le.trans inf_le_right)

variable (R : Type) [CommRing R] (N : ℕ)

end ArithCoh.TwistGeneration
