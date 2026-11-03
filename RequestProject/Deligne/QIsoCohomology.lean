import RequestProject.Deligne.TwoTermComp

/-!
# Cohomology of a quasi-isomorphism of two-term complexes (A06)

For a quasi-isomorphism `(f₀, f₁) : [P⁰ → P¹] → [Q⁰ → Q¹]` in the sense of `IsQIso` (exact cone):
* `IsQIso.cohH0Equiv`: `ker d ≃ ker d'` (induced by `f₀`);
* `IsQIso.cohH1Equiv`: `P¹/im d ≃ Q¹/im d'` (induced by `f₁`).
Over any commutative ring.
-/

noncomputable section
open Module
namespace ArithCoh.Deligne
universe u
variable {R : Type*} [CommRing R] {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

/-- `H⁰(f) : ker d → ker d'`. -/
def IsQIso.cohH0Map (hq : IsQIso d d' f0 f1) : LinearMap.ker d →ₗ[R] LinearMap.ker d' :=
  f0.restrict fun x (hx : d x = 0) => by
    change d' (f0 x) = 0
    rw [← hq.comm, hx, map_zero]

theorem IsQIso.cohH0Map_bijective (hq : IsQIso d d' f0 f1) : Function.Bijective hq.cohH0Map := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : f0 x = f0 y := congrArg Subtype.val hxy
    have hx' : d x = 0 := hx
    have hy' : d y = 0 := hy
    exact Subtype.ext (hq.inj (by simp [coneIn_apply, hx', hy', hxy']))
  · rintro ⟨q, hq'⟩
    have hq'' : d' q = 0 := hq'
    obtain ⟨x, hx⟩ := (hq.exact ((0 : P1), q)).mp (by simp [coneOut_apply, hq''])
    simp only [coneIn_apply, Prod.mk.injEq] at hx
    exact ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩

/-- **`H⁰` of a quasi-isomorphism**: `ker d ≃ ker d'`. -/
def IsQIso.cohH0Equiv (hq : IsQIso d d' f0 f1) : LinearMap.ker d ≃ₗ[R] LinearMap.ker d' :=
  LinearEquiv.ofBijective hq.cohH0Map hq.cohH0Map_bijective

/-- `H¹(f) : P¹/d → Q¹/d'`. -/
def IsQIso.cohH1Map (hq : IsQIso d d' f0 f1) :
    (P1 ⧸ LinearMap.range d) →ₗ[R] (Q1 ⧸ LinearMap.range d') :=
  Submodule.mapQ _ _ f1 (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f0 x, (hq.comm x).symm⟩)

theorem IsQIso.cohH1Map_bijective (hq : IsQIso d d' f0 f1) : Function.Bijective hq.cohH1Map := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      rw [LinearMap.mem_ker] at hz
      change Submodule.Quotient.mk (f1 y) = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨q, hq'⟩ := hz
      obtain ⟨x, hx⟩ := (hq.exact (y, q)).mp (by simp [coneOut_apply, hq'])
      simp only [coneIn_apply, Prod.mk.injEq] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx.1⟩
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      obtain ⟨⟨y, q⟩, hyq⟩ := hq.surj w
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      change Submodule.Quotient.mk (f1 y) = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq, ← hyq, coneOut_apply]
      simp

/-- **`H¹` of a quasi-isomorphism**: `P¹/d ≃ Q¹/d'`. -/
def IsQIso.cohH1Equiv (hq : IsQIso d d' f0 f1) :
    (P1 ⧸ LinearMap.range d) ≃ₗ[R] (Q1 ⧸ LinearMap.range d') :=
  LinearEquiv.ofBijective hq.cohH1Map hq.cohH1Map_bijective

end ArithCoh.Deligne
