module

public import RequestProject.DRR.ProjectAdapter
public import Mathlib.Algebra.Module.SnakeLemma

/-!
# λ-classes are multiplicative on short exact sequences of two-term complexes

Over a Dedekind domain `R` (fraction field `K`), a two-term complex `d : C⁰ → C¹` whose cohomology
modules are finitely generated has the class

`twoTermClass K d = Det H⁰(d) · (Det H¹(d))⁻¹ ∈ Pic R`.

For a finite projective model this is `lambdaClass` (`lambdaClass_eq_modDet`). For the actual Čech
complex of a sheaf it is `modelLambdaClass` of any finite projective model
(`modelLambdaClass_eq_twoTermClass`). Torsion in `H¹` is retained throughout.

* `modDet_six`: along an exact sequence `0 → X₁ → X₂ → X₃ → X₄ → X₅ → X₆ → 0` of finitely
  generated modules, `Det X₁ · Det X₃ · Det X₅ = Det X₂ · Det X₄ · Det X₆`.
* `twoTermClass_exact`: for a short exact sequence of two-term complexes `0 → A → B → C → 0`
  (degreewise exact, commuting squares), the snake lemma's six-term sequence gives
  `twoTermClass B = twoTermClass A · twoTermClass C`.
* `twoTermClass_exact_of_H1_subsingleton`: if moreover `H¹(C) = 0`, then
  `twoTermClass B = twoTermClass A · Det H⁰(C)`. This is the algebraic core of **class-level
  divisor insertion** `[λ(M(D))] = [λ(M)] · [det π_*(M(D)|_D)]`. The sequence
  `0 → M → M(D) → M(D)|_D → 0` gives such a short exact sequence of Čech complexes, and
  `M(D)|_D` has no `H¹` because `D` is affine.
* `modelLambdaClass_exact`, `modelLambdaClass_exact_of_H1_subsingleton`: the same statements for
  finite projective models of actual (Čech) complexes.

Everything is class-level. No canonical determinant-line isomorphism is claimed.
-/

@[expose] public section

namespace ArithCoh.DRR

universe u

section Helpers

variable {R : Type*} [CommRing R] {X Y Z : Type*} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

/-- Exactness is unchanged by restricting the second map to its range. -/
lemma exact_rangeRestrict {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (h : Function.Exact f g) :
    Function.Exact f g.rangeRestrict := fun y => by
  rw [← h y]
  constructor
  · intro hy
    simpa using congrArg Subtype.val hy
  · intro hy
    exact Subtype.ext (by simpa using hy)

/-- The inclusion of the range of `f` followed by `g`, when `f, g` are exact. -/
lemma exact_subtype_range {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (h : Function.Exact f g) :
    Function.Exact (LinearMap.range f).subtype g := fun y => by
  rw [h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨f x, x, rfl⟩, rfl⟩
  · rintro ⟨⟨_, x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

/-- A commutative-group identity used to rearrange the six-term product. -/
lemma commGroup_six {G : Type*} [CommGroup G] {a0 a1 b0 b1 c0 c1 : G}
    (h : a0 * c0 * b1 = b0 * a1 * c1) : b0 * b1⁻¹ = a0 * a1⁻¹ * (c0 * c1⁻¹) :=
  calc b0 * b1⁻¹ = (b0 * a1 * c1) * (a1⁻¹ * c1⁻¹ * b1⁻¹) := by
        rw [show (b0 * a1 * c1) * (a1⁻¹ * c1⁻¹ * b1⁻¹) = b0 * b1⁻¹ * (a1 * a1⁻¹) * (c1 * c1⁻¹) by
          ac_rfl, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    _ = (a0 * c0 * b1) * (a1⁻¹ * c1⁻¹ * b1⁻¹) := by rw [h]
    _ = a0 * a1⁻¹ * (c0 * c1⁻¹) * (b1 * b1⁻¹) := by ac_rfl
    _ = a0 * a1⁻¹ * (c0 * c1⁻¹) := by rw [mul_inv_cancel, mul_one]

end Helpers

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K]

section Six

/-- `Det` of the zero module is trivial. -/
theorem modDet_subsingleton (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T]
    [Subsingleton T] : modDet (R := R) K T = 1 := by
  rw [modDet_of_projective, stClass_subsingleton]

/-- **Alternating product along a six-term exact sequence** of finitely generated modules over a
Dedekind domain. -/
theorem modDet_six {X₁ X₂ X₃ X₄ X₅ X₆ : Type u}
    [AddCommGroup X₁] [Module R X₁] [Module.Finite R X₁]
    [AddCommGroup X₂] [Module R X₂] [Module.Finite R X₂]
    [AddCommGroup X₃] [Module R X₃] [Module.Finite R X₃]
    [AddCommGroup X₄] [Module R X₄] [Module.Finite R X₄]
    [AddCommGroup X₅] [Module R X₅] [Module.Finite R X₅]
    [AddCommGroup X₆] [Module R X₆] [Module.Finite R X₆]
    (a : X₁ →ₗ[R] X₂) (b : X₂ →ₗ[R] X₃) (c : X₃ →ₗ[R] X₄) (e : X₄ →ₗ[R] X₅) (h : X₅ →ₗ[R] X₆)
    (ha : Function.Injective a) (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hce : Function.Exact c e) (heh : Function.Exact e h) (hh : Function.Surjective h) :
    modDet (R := R) K X₁ * modDet (R := R) K X₃ * modDet (R := R) K X₅ =
      modDet (R := R) K X₂ * modDet (R := R) K X₄ * modDet (R := R) K X₆ := by
  have e1 := modDet_exact (R := R) K a b.rangeRestrict ha b.surjective_rangeRestrict
    (exact_rangeRestrict hab)
  have e2 := modDet_exact (R := R) K (LinearMap.range b).subtype c.rangeRestrict
    Subtype.val_injective c.surjective_rangeRestrict (exact_rangeRestrict (exact_subtype_range hbc))
  have e3 := modDet_exact (R := R) K (LinearMap.range c).subtype e.rangeRestrict
    Subtype.val_injective e.surjective_rangeRestrict (exact_rangeRestrict (exact_subtype_range hce))
  have e4 := modDet_exact (R := R) K (LinearMap.range e).subtype h Subtype.val_injective hh
    (exact_subtype_range heh)
  rw [e1, e2, e3, e4]
  ac_rfl

end Six

section TwoTerm

/-- **The class of a two-term complex** with finitely generated cohomology:
`Det H⁰ · (Det H¹)⁻¹`, torsion in `H¹` included. -/
noncomputable def twoTermClass {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
    [Module R C1] (d : C0 →ₗ[R] C1) [Module.Finite R (TwoTermH0 d)]
    [Module.Finite R (TwoTermH1 d)] : CommRing.Pic R :=
  modDet K (TwoTermH0 d) * (modDet K (TwoTermH1 d))⁻¹

variable {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}

/-- **λ-classes are multiplicative on short exact sequences of two-term complexes.** Given exact
rows `0 → A⁰ → B⁰ → C⁰ → 0`, `0 → A¹ → B¹ → C¹ → 0` and commuting squares, the six-term sequence
`0 → H⁰A → H⁰B → H⁰C → H¹A → H¹B → H¹C → 0` of the snake lemma gives
`twoTermClass B = twoTermClass A · twoTermClass C`. -/
theorem twoTermClass_exact
    (f0 : A0 →ₗ[R] B0) (g0 : B0 →ₗ[R] C0) (f1 : A1 →ₗ[R] B1) (g1 : B1 →ₗ[R] C1)
    (hf0 : Function.Injective f0) (hg0 : Function.Surjective g0) (h0 : Function.Exact f0 g0)
    (hf1 : Function.Injective f1) (hg1 : Function.Surjective g1) (h1 : Function.Exact f1 g1)
    (sqA : f1 ∘ₗ dA = dB ∘ₗ f0) (sqB : g1 ∘ₗ dB = dC ∘ₗ g0)
    [Module.Finite R (TwoTermH0 dA)] [Module.Finite R (TwoTermH1 dA)]
    [Module.Finite R (TwoTermH0 dB)] [Module.Finite R (TwoTermH1 dB)]
    [Module.Finite R (TwoTermH0 dC)] [Module.Finite R (TwoTermH1 dC)] :
    twoTermClass K dB = twoTermClass K dA * twoTermClass K dC := by
  have hA : ∀ x, f1 (dA x) = dB (f0 x) := fun x => LinearMap.congr_fun sqA x
  have hB : ∀ x, g1 (dB x) = dC (g0 x) := fun x => LinearMap.congr_fun sqB x
  -- the maps of the six-term sequence
  let a : TwoTermH0 dA →ₗ[R] TwoTermH0 dB := f0.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hA, hx, map_zero]
  let b : TwoTermH0 dB →ₗ[R] TwoTermH0 dC := g0.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hB, hx, map_zero]
  let c : TwoTermH0 dC →ₗ[R] TwoTermH1 dA :=
    SnakeLemma.δ' dA dB dC f0 g0 h0 f1 g1 h1 sqA sqB (LinearMap.ker dC).subtype
      (LinearMap.exact_subtype_ker_map dC) (LinearMap.range dA).mkQ
      (LinearMap.exact_map_mkQ_range dA) hg0 hf1
  let e : TwoTermH1 dA →ₗ[R] TwoTermH1 dB :=
    (LinearMap.range dA).mapQ (LinearMap.range dB) f1 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨f0 x, (hA x).symm⟩)
  let hq : TwoTermH1 dB →ₗ[R] TwoTermH1 dC :=
    (LinearMap.range dB).mapQ (LinearMap.range dC) g1 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨g0 x, (hB x).symm⟩)
  -- exactness of the six-term sequence
  have ha : Function.Injective a := fun x y hxy =>
    Subtype.ext (hf0 (congrArg Subtype.val hxy))
  have hab : Function.Exact a b := by
    intro y
    constructor
    · intro hy
      have hy' : g0 y.1 = 0 := congrArg Subtype.val hy
      obtain ⟨x, hx⟩ := (h0 y.1).mp hy'
      have hxA : x ∈ TwoTermH0 dA := by
        rw [TwoTermH0, LinearMap.mem_ker]
        apply hf1
        rw [hA, hx, map_zero]
        exact y.2
      exact ⟨⟨x, hxA⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (h0.apply_apply_eq_zero x.1)
  have hbc : Function.Exact b c :=
    SnakeLemma.exact_δ'_right (i₁ := dA) (i₂ := dB) (i₃ := dC) (f₁ := f0) (f₂ := g0) (hf := h0)
      (g₁ := f1) (g₂ := g1) (hg := h1) (h₁ := sqA) (h₂ := sqB)
      (ι₂ := (LinearMap.ker dB).subtype) (hι₂ := LinearMap.exact_subtype_ker_map dB)
      (ι₃ := (LinearMap.ker dC).subtype) (hι₃ := LinearMap.exact_subtype_ker_map dC)
      (π₁ := (LinearMap.range dA).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range dA) hg0 hf1 b
      (LinearMap.ext fun _ => rfl) Subtype.val_injective
  have hce : Function.Exact c e :=
    SnakeLemma.exact_δ'_left (i₁ := dA) (i₂ := dB) (i₃ := dC) (f₁ := f0) (f₂ := g0) (hf := h0)
      (g₁ := f1) (g₂ := g1) (hg := h1) (h₁ := sqA) (h₂ := sqB)
      (ι₃ := (LinearMap.ker dC).subtype) (hι₃ := LinearMap.exact_subtype_ker_map dC)
      (π₁ := (LinearMap.range dA).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range dA)
      (π₂ := (LinearMap.range dB).mkQ) (hπ₂ := LinearMap.exact_map_mkQ_range dB) hg0 hf1 e
      (LinearMap.ext fun _ => rfl) (Submodule.mkQ_surjective _)
  have heh : Function.Exact e hq := by
    intro z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
      have hz' : g1 y ∈ LinearMap.range dC :=
        (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨w, hw⟩ := hz'
      obtain ⟨v, rfl⟩ := hg0 w
      have hker : g1 (y - dB v) = 0 := by rw [map_sub, hB, hw, sub_self]
      obtain ⟨u, hu⟩ := (h1 _).mp hker
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      change Submodule.Quotient.mk (f1 u) = Submodule.Quotient.mk y
      rw [hu, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
      exact ⟨v, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
      change Submodule.Quotient.mk (g1 (f1 u)) = 0
      rw [h1.apply_apply_eq_zero, Submodule.Quotient.mk_zero]
  have hhq : Function.Surjective hq := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, rfl⟩ := hg1 y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hsix := modDet_six (R := R) K a b c e hq ha hab hbc hce heh hhq
  exact commGroup_six hsix

/-- **Class-level divisor insertion (algebraic core).** If the third complex has no `H¹`, then
`twoTermClass B = twoTermClass A · Det H⁰(C)`. -/
theorem twoTermClass_exact_of_H1_subsingleton
    (f0 : A0 →ₗ[R] B0) (g0 : B0 →ₗ[R] C0) (f1 : A1 →ₗ[R] B1) (g1 : B1 →ₗ[R] C1)
    (hf0 : Function.Injective f0) (hg0 : Function.Surjective g0) (h0 : Function.Exact f0 g0)
    (hf1 : Function.Injective f1) (hg1 : Function.Surjective g1) (h1 : Function.Exact f1 g1)
    (sqA : f1 ∘ₗ dA = dB ∘ₗ f0) (sqB : g1 ∘ₗ dB = dC ∘ₗ g0)
    [Module.Finite R (TwoTermH0 dA)] [Module.Finite R (TwoTermH1 dA)]
    [Module.Finite R (TwoTermH0 dB)] [Module.Finite R (TwoTermH1 dB)]
    [Module.Finite R (TwoTermH0 dC)] [Module.Finite R (TwoTermH1 dC)]
    [Subsingleton (TwoTermH1 dC)] :
    twoTermClass K dB = twoTermClass K dA * modDet K (TwoTermH0 dC) := by
  rw [twoTermClass_exact K f0 g0 f1 g1 hf0 hg0 h0 hf1 hg1 h1 sqA sqB]
  unfold twoTermClass
  rw [modDet_subsingleton K (TwoTermH1 dC), inv_one, mul_one]

end TwoTerm

section Models

variable {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}

/-- A finite projective model computes the class of the complex it models. -/
theorem modelLambdaClass_eq_twoTermClass [Module.Finite R (TwoTermH0 dA)]
    [Module.Finite R (TwoTermH1 dA)] (M : ArithCoh.FiniteProjectiveModel R dA) :
    modelLambdaClass K M = twoTermClass K dA :=
  modelLambdaClass_eq_cohomology K M

/-- **Multiplicativity of model λ-classes** on a short exact sequence of the modelled complexes. -/
theorem modelLambdaClass_exact
    (f0 : A0 →ₗ[R] B0) (g0 : B0 →ₗ[R] C0) (f1 : A1 →ₗ[R] B1) (g1 : B1 →ₗ[R] C1)
    (hf0 : Function.Injective f0) (hg0 : Function.Surjective g0) (h0 : Function.Exact f0 g0)
    (hf1 : Function.Injective f1) (hg1 : Function.Surjective g1) (h1 : Function.Exact f1 g1)
    (sqA : f1 ∘ₗ dA = dB ∘ₗ f0) (sqB : g1 ∘ₗ dB = dC ∘ₗ g0)
    [Module.Finite R (TwoTermH0 dA)] [Module.Finite R (TwoTermH1 dA)]
    [Module.Finite R (TwoTermH0 dB)] [Module.Finite R (TwoTermH1 dB)]
    [Module.Finite R (TwoTermH0 dC)] [Module.Finite R (TwoTermH1 dC)]
    (MA : ArithCoh.FiniteProjectiveModel R dA) (MB : ArithCoh.FiniteProjectiveModel R dB)
    (MC : ArithCoh.FiniteProjectiveModel R dC) :
    modelLambdaClass K MB = modelLambdaClass K MA * modelLambdaClass K MC := by
  rw [modelLambdaClass_eq_twoTermClass, modelLambdaClass_eq_twoTermClass,
    modelLambdaClass_eq_twoTermClass]
  exact twoTermClass_exact K f0 g0 f1 g1 hf0 hg0 h0 hf1 hg1 h1 sqA sqB

/-- **Class-level divisor insertion for models**: `[λ(B)] = [λ(A)] · Det H⁰(C)` when `H¹(C) = 0`. -/
theorem modelLambdaClass_exact_of_H1_subsingleton
    (f0 : A0 →ₗ[R] B0) (g0 : B0 →ₗ[R] C0) (f1 : A1 →ₗ[R] B1) (g1 : B1 →ₗ[R] C1)
    (hf0 : Function.Injective f0) (hg0 : Function.Surjective g0) (h0 : Function.Exact f0 g0)
    (hf1 : Function.Injective f1) (hg1 : Function.Surjective g1) (h1 : Function.Exact f1 g1)
    (sqA : f1 ∘ₗ dA = dB ∘ₗ f0) (sqB : g1 ∘ₗ dB = dC ∘ₗ g0)
    [Module.Finite R (TwoTermH0 dA)] [Module.Finite R (TwoTermH1 dA)]
    [Module.Finite R (TwoTermH0 dB)] [Module.Finite R (TwoTermH1 dB)]
    [Module.Finite R (TwoTermH0 dC)] [Module.Finite R (TwoTermH1 dC)]
    [Subsingleton (TwoTermH1 dC)]
    (MA : ArithCoh.FiniteProjectiveModel R dA) (MB : ArithCoh.FiniteProjectiveModel R dB) :
    modelLambdaClass K MB = modelLambdaClass K MA * modDet K (TwoTermH0 dC) := by
  rw [modelLambdaClass_eq_twoTermClass, modelLambdaClass_eq_twoTermClass]
  exact twoTermClass_exact_of_H1_subsingleton K f0 g0 f1 g1 hf0 hg0 h0 hf1 hg1 h1 sqA sqB

end Models

end ArithCoh.DRR
