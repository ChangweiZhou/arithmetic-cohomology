module

public import Mathlib.Algebra.Exact

/-! Original algebraic Cone section of LambdaClass, with no class-level continuation. -/
@[expose] public section

namespace ArithCoh.DRR

section Cone

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

/-- `(f0, f1)` is a quasi-isomorphism of two-term complexes `d : P0 → P1` and `d' : Q0 → Q1`:
a chain map inducing bijections `ker d ≃ ker d'` and `coker d ≃ coker d'`, stated elementwise. -/
structure IsTwoTermQuasiIso (d : P0 →ₗ[R] P1) (d' : Q0 →ₗ[R] Q1) (f0 : P0 →ₗ[R] Q0)
    (f1 : P1 →ₗ[R] Q1) : Prop where
  comm : ∀ p, f1 (d p) = d' (f0 p)
  inj0 : ∀ p, d p = 0 → f0 p = 0 → p = 0
  surj0 : ∀ q, d' q = 0 → ∃ p, d p = 0 ∧ f0 p = q
  inj1 : ∀ x, f1 x ∈ LinearMap.range d' → x ∈ LinearMap.range d
  surj1 : ∀ z, ∃ x, z - f1 x ∈ LinearMap.range d'

/-- The first map of the cone sequence, `p ↦ (-d p, f0 p)`. -/
def coneIn (d : P0 →ₗ[R] P1) (f0 : P0 →ₗ[R] Q0) : P0 →ₗ[R] P1 × Q0 :=
  LinearMap.prod (-d) f0

/-- The second map of the cone sequence, `(x, y) ↦ f1 x + d' y`. -/
def coneOut (d' : Q0 →ₗ[R] Q1) (f1 : P1 →ₗ[R] Q1) : P1 × Q0 →ₗ[R] Q1 :=
  LinearMap.coprod f1 d'

variable {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

theorem coneIn_injective (h : IsTwoTermQuasiIso d d' f0 f1) :
    Function.Injective (coneIn d f0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h1 : -d p = 0 := congrArg Prod.fst hp
  have h2 : f0 p = 0 := congrArg Prod.snd hp
  exact h.inj0 p (neg_eq_zero.mp h1) h2

theorem coneOut_surjective (h : IsTwoTermQuasiIso d d' f0 f1) :
    Function.Surjective (coneOut d' f1) := by
  intro z
  obtain ⟨x, hx⟩ := h.surj1 z
  obtain ⟨y, hy⟩ := hx
  refine ⟨(x, y), ?_⟩
  simp [coneOut, hy]

theorem cone_exact (h : IsTwoTermQuasiIso d d' f0 f1) :
    Function.Exact (coneIn d f0) (coneOut d' f1) := by
  intro ⟨x, y⟩
  constructor
  · intro hxy
    simp only [coneOut, LinearMap.coprod_apply] at hxy
    -- the class of `x` in `coker d` maps to `0` in `coker d'`
    have hx : x ∈ LinearMap.range d :=
      h.inj1 x ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hxy).symm⟩
    obtain ⟨p', rfl⟩ := hx
    -- `f0 p' + y` lies in `ker d'`
    have hker : d' (f0 p' + y) = 0 := by
      rw [map_add, ← h.comm]; exact hxy
    obtain ⟨q, hq, hfq⟩ := h.surj0 _ hker
    refine ⟨-p' + q, Prod.ext ?_ ?_⟩
    · simp [coneIn, hq]
    · simp [coneIn, hfq]
  · rintro ⟨p, hp⟩
    rw [← hp]
    simp [coneOut, coneIn, h.comm]

end Cone

end ArithCoh.DRR
