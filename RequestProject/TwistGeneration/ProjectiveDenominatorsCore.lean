module

public import RequestProject.TwistGeneration.FiniteDenominatorGluingCore
public import RequestProject.TwistGeneration.CoordinateBasicOpenCore
public import RequestProject.TwistGeneration.AffineDenominators

/-! Constructive projective denominator clearing for a genuine quasicoherent
module sheaf on the one canonical projective space. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective
namespace ArithCoh.TwistGeneration
universe u

@[simp] lemma resR_eq_resO {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    resR h = resO h := rfl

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

/-- TP2 in chart coordinates: every actual local section has compatible
coefficients for a sufficiently positive twist, and its original coefficient
is unchanged in the `X_i` frame. Both denominator exponents are constructed
from finitely many genuine affine localizations. -/
theorem projective_exists_twisted_coefficients
    (F : (space R N).Modules) [F.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(F, standardOpen R N i)) :
    ∃ (m : ℕ) (t : ∀ j, Γ(F, standardOpen R N j)),
      (∀ j k, resM F inf_le_left (t j) =
        coordinateRatio R N j k ^ m • resM F inf_le_right (t k)) ∧ t i = s := by
  have hprod (j k : Fin (N + 1)) :
      resO inf_le_left (coordinateSection R N j i) =
        coordinateRatio R N j k * resO inf_le_right (coordinateSection R N k i) :=
    (coordinateSection_comp_of_le R N j k i inf_le_left inf_le_right).symm
  obtain ⟨m, t, ht, hs⟩ := finite_denominator_gluing F (standardOpen R N)
    (standardOpen R N i) (fun j => coordinateSection R N j i)
    (coordinateRatio R N) hprod s
    (fun j => affine_lift_intersection F (standardOpen_isAffine R N j)
      (coordinateSection R N j i) (coordinateSection_basicOpen R N j i) s)
    (fun j k t ht => affine_kill_intersection F
      (show IsAffineOpen (standardOpen R N j ⊓ standardOpen R N k) from
        (coordinateSection_basicOpen R N j k) ▸
          (standardOpen_isAffine R N j).basicOpen (coordinateSection R N j k))
      (resO inf_le_left (coordinateSection R N j i))
      (coordinateSection_basicOpen_overlap R N j k i) t ht)
  refine ⟨m, t, ht, ?_⟩
  have hh := hs i (standardOpen R N i) le_rfl le_rfl
  simpa only [resM_refl, resR_eq_resO, coordinateSection_self, one_pow, one_smul] using hh

/-- Raising the twist multiplies each actual coefficient by the required
coordinate power. It preserves the original `X_i`-frame coefficient. -/
theorem projective_twisted_coefficients_raise
    (F : (space R N).Modules) (i : Fin (N + 1)) (m q : ℕ)
    (t : ∀ j, Γ(F, standardOpen R N j))
    (ht : ∀ j k, resM F inf_le_left (t j) =
      coordinateRatio R N j k ^ m • resM F inf_le_right (t k)) :
    (∀ j k,
      resM F inf_le_left (coordinateSection R N j i ^ q • t j) =
        coordinateRatio R N j k ^ (m + q) •
          resM F inf_le_right (coordinateSection R N k i ^ q • t k)) ∧
      coordinateSection R N i i ^ q • t i = t i := by
  constructor
  · intro j k
    have hprod := (coordinateSection_comp_of_le R N j k i
      (show standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
        from inf_le_left) inf_le_right).symm
    change resO inf_le_left (coordinateSection R N j i) =
      coordinateRatio R N j k * resO inf_le_right (coordinateSection R N k i) at hprod
    simp only [resM_smul, resR_eq_resO, map_pow]
    rw [ht j k, hprod, mul_pow, pow_add]
    simp only [← mul_smul]
    congr 1
    ring
  · have hi : coordinateSection R N i i = 1 := by
      simpa only [resO_refl] using coordinateSection_self R N i le_rfl
    rw [hi, one_pow, one_smul]

/-- Every sufficiently large twist extends the given local section. This
form is suitable for taking one common twist for finitely many generators. -/
theorem projective_exists_eventually_twisted_coefficients
    (F : (space R N).Modules) [F.IsQuasicoherent]
    (i : Fin (N + 1)) (s : Γ(F, standardOpen R N i)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ t : ∀ j, Γ(F, standardOpen R N j),
        (∀ j k, resM F inf_le_left (t j) =
          coordinateRatio R N j k ^ m • resM F inf_le_right (t k)) ∧ t i = s := by
  obtain ⟨m₀, t, ht, hi⟩ := projective_exists_twisted_coefficients R N F i s
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨ht', hi'⟩ := projective_twisted_coefficients_raise R N F i m₀ (m - m₀) t ht
  refine ⟨fun j => coordinateSection R N j i ^ (m - m₀) • t j, ?_, hi'.trans hi⟩
  simpa only [Nat.add_sub_of_le hm] using ht'

end ArithCoh.TwistGeneration
