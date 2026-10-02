module

public import RequestProject.DRR.Steinitz

/-!
# Class-level model independence of the determinant of a two-term complex (DET1, class level)

For a two-term complex `d : P⁰ → P¹` of finitely generated modules over a Dedekind domain `R`
(fraction field `K`), put

  `lambdaClass K d := stClass R K P⁰ * (stClass R K P¹)⁻¹ ∈ Pic R`.

The main result `lambdaClass_eq_of_qiso`: if `(f⁰, f¹)` is a quasi-isomorphism of two-term complexes
`d → d'` and the target term `Q¹` is projective, then `lambdaClass K d = lambdaClass K d'`.

The proof uses the cone sequence `0 → P⁰ → P¹ × Q⁰ → Q¹ → 0`, which is exact because `(f⁰, f¹)` is a
quasi-isomorphism, and splits because `Q¹` is projective.  Multiplicativity and isomorphism
invariance of `stClass` then give `St P⁰ · St Q¹ = St P¹ · St Q⁰`.

This is a statement about *classes in `Pic R`*.  It does not construct a canonical identification
of the generic-fibre lines of the two determinants; that finer statement is part of the global
normalisation (MUM-glob) and is not claimed here.
-/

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

section Class

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Finite R P1] [Module.Finite R Q0] [Module.Finite R Q1]

/-- The Picard class of the determinant of the two-term complex `d : P0 → P1`
(cohomological degrees `0`, `1`): `[det P0] · [det P1]⁻¹`. -/
noncomputable def lambdaClass (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    [Module.Finite R P0] [Module.Finite R P1] (_d : P0 →ₗ[R] P1) : CommRing.Pic R :=
  stClass R K P0 * (stClass R K P1)⁻¹

variable {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

/-- **Cone identity.**  For a quasi-isomorphism of two-term complexes whose target term `Q¹` is
projective, `St P⁰ · St Q¹ = St P¹ · St Q⁰`. -/
theorem stClass_cone [Module.Projective R Q1] (h : IsTwoTermQuasiIso d d' f0 f1) :
    stClass R K P0 * stClass R K Q1 = stClass R K P1 * stClass R K Q0 := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (coneOut d' f1) LinearMap.id
    (coneOut_surjective h)
  have e := ((cone_exact h).splitSurjectiveEquiv (coneIn_injective h)) ⟨l, hl⟩
  have h1 : stClass R K (P1 × Q0) = stClass R K (P0 × Q1) := stClass_congr e.1
  rw [stClass_prod, stClass_prod] at h1
  exact h1.symm

/-- **DET1, class level.**  The class of the determinant of a two-term complex of finitely generated
modules over a Dedekind domain is invariant under quasi-isomorphisms whose target has projective
top term. -/
theorem lambdaClass_eq_of_qiso [Module.Projective R Q1] (h : IsTwoTermQuasiIso d d' f0 f1) :
    lambdaClass (R := R) K d = lambdaClass (R := R) K d' := by
  have := stClass_cone (K := K) h
  unfold lambdaClass
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
  exact this.trans (mul_comm _ _)

end Class

end ArithCoh.DRR
