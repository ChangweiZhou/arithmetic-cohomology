import RequestProject.Deligne.TwoChartDuality

/-!
# Serre duality for general two-chart data, from lattice conditions (D4d-1)

Over any commutative ring `R`. This applies to any relative curve with two-chart Čech data:
* `L` given by `(M₀, M₁, M₀₁; r₀, r₁)`, with images `A = r₀(M₀)`, `B = r₁(M₁)`;
* `L' = ω ⊗ L^{-1}` given by `(N₀, N₁, N₀₁; s₀, s₁)`, with images `A'`, `B'`;
* a residue pairing `β : M₀₁ × N₀₁ → R`.

**`LatticeDuality`** collects the local conditions:
* the residue theorem on each chart: `A' ⊆ A^⊥`, `B' ⊆ B^⊥`;
* local duality: `A^⊥ ⊆ A'`, `B^⊥ ⊆ B'`, with `s₀`, `s₁` injective;
* nondegeneracy of `β`;
* Fredholm representability: a functional vanishing on `A` that agrees on `B` with a residue
  functional is a residue functional.

**`isSerreDuality_of_lattice`**. Under these conditions, Serre duality in D4b-2's sense
(`IsSerreDuality`: `C(L') → P^∨[−1]` is a quasi-isomorphism) holds for **every** perfect model
`P → C(L)` whose degree-zero functionals are restrictions of
`φ(dP ·) + β(r₀ ·, α) + β(r₁ ·, γ)` (`hext`). The proof is a direct cone computation:
* injectivity from nondegeneracy;
* exactness by descending a functional along `P¹ × C⁰ ↠ C¹` and representing it;
* surjectivity from `hext`.

**The window (pole-order truncation) model.** For a window `f : Rⁿ → M₀₁` with
`M₀₁ = im f + im d` and `M₀₁` projective, take D4b-1's fibre-product model `fpP0 d f`.
Suppose it lies in a box `Rⁿ × (M₀ᶠ × M₁ᶠ)` (degree bounds `hb`). Then:
* it is a retract of the box (`fpRetr`), so it is finite (`fp_finite_of_box`) and projective
  (`fp_projective_of_box`) whenever the box is;
* `hext` holds whenever the functionals on `M₀ᶠ`, `M₁ᶠ` are residue functionals (`fp_hext`).

**Reuse.** D4b-1 (`cech2`, `fpP0`, `fpD`, `fpU0`); D4b-2 (`phi0`, `phi1`, `dualD`,
`IsSerreDuality`); D1b (`coneIn`, `coneOut`, `IsQIso`).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]
  {M0 M1 M01 N0 N1 N01 : Type u} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  [AddCommGroup M01] [Module R M01] [AddCommGroup N0] [Module R N0] [AddCommGroup N1]
  [Module R N1] [AddCommGroup N01] [Module R N01]
  (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) (s0 : N0 →ₗ[R] N01) (s1 : N1 →ₗ[R] N01)
  (β : M01 →ₗ[R] N01 →ₗ[R] R)

/-- **Lattice conditions** for Serre duality in two-chart form:
* `van0`, `van1`: `A' ⊆ A^⊥`, `B' ⊆ B^⊥` (the residue theorem on each chart);
* `ann0`, `ann1`: `A^⊥ ⊆ A'`, `B^⊥ ⊆ B'` (local duality: the dual chart modules are exactly the
  annihilators);
* `inj0`, `inj1`: the dual restriction maps are injective;
* `nondeg`: the residue pairing is nondegenerate in the second variable;
* `rep` (**Fredholm representability**): a functional on `M₀₁` that vanishes on `A` and agrees
  on `B` with a residue functional `β(·, μ)` is itself a residue functional. -/
structure LatticeDuality : Prop where
  van0 : ∀ m n, β (r0 m) (s0 n) = 0
  van1 : ∀ m n, β (r1 m) (s1 n) = 0
  ann0 : ∀ a', (∀ m, β (r0 m) a' = 0) → ∃ n, s0 n = a'
  ann1 : ∀ b', (∀ m, β (r1 m) b' = 0) → ∃ n, s1 n = b'
  inj0 : Function.Injective s0
  inj1 : Function.Injective s1
  nondeg : ∀ a', (∀ c, β c a' = 0) → a' = 0
  rep : ∀ χ : Module.Dual R M01, (∀ m, χ (r0 m) = 0) → ∀ μ, (∀ m, χ (r1 m) = β (r1 m) μ) →
    ∃ a', ∀ c, χ c = β c a'

variable {r0 r1 s0 s1 β}
variable {P0 P1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  {dP : P0 →ₗ[R] P1} {u0 : P0 →ₗ[R] M0 × M1} {u1 : P1 →ₗ[R] M01}

/-- The descent of a functional on `P¹ × C⁰` vanishing on the image of the model along the
surjection `P¹ × C⁰ → C¹`. -/
def descend (hP : IsQIso dP (cech2 r0 r1) u0 u1) (χt : (P1 × (M0 × M1)) →ₗ[R] R)
    (hχ : ∀ p, χt (dP p, u0 p) = 0) : Module.Dual R M01 :=
  (LinearMap.range (coneIn dP u0)).liftQ χt (by
      rintro _ ⟨p, rfl⟩
      exact hχ p) ∘ₗ
    (Submodule.quotEquivOfEq _ _ hP.exact.linearMap_ker_eq).toLinearMap ∘ₗ
      ((coneOut (cech2 r0 r1) u1).quotKerEquivOfSurjective hP.surj).symm.toLinearMap

lemma descend_apply (hP : IsQIso dP (cech2 r0 r1) u0 u1) (χt : (P1 × (M0 × M1)) →ₗ[R] R)
    (hχ : ∀ p, χt (dP p, u0 p) = 0) (v : P1 × (M0 × M1)) :
    descend hP χt hχ (u1 v.1 - cech2 r0 r1 v.2) = χt v := by
  have hv : (coneOut (cech2 r0 r1) u1).quotKerEquivOfSurjective hP.surj
      (Submodule.Quotient.mk v) = u1 v.1 - cech2 r0 r1 v.2 := rfl
  simp only [descend, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hv,
    LinearEquiv.symm_apply_apply]
  rfl

/-- **Serre duality from lattice conditions.** For two-chart data satisfying the lattice
conditions and any perfect model `u : P → C(L)` whose degree-zero functionals extend
(`hext`), the residue pairing gives a quasi-isomorphism `C(L') → P^∨[−1]`. -/
theorem isSerreDuality_of_lattice (hL : LatticeDuality r0 r1 s0 s1 β)
    (hP : IsQIso dP (cech2 r0 r1) u0 u1)
    (hext : ∀ ψ : Module.Dual R P0, ∃ φ : Module.Dual R P1, ∃ α γ : N01,
      ∀ p, ψ p = φ (dP p) + β (r0 (u0 p).1) α + β (r1 (u0 p).2) γ) :
    IsSerreDuality r1 s0 s1 β dP u0 u1 where
  inj := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    simp only [coneIn_apply, Prod.mk_eq_zero] at hn
    obtain ⟨h1, h2⟩ := hn
    have hd : s1 n.2 = s0 n.1 := by
      rw [cech2_apply] at h1; exact sub_eq_zero.mp h1
    have ha : s0 n.1 = 0 := by
      apply hL.nondeg
      intro c
      obtain ⟨⟨y, q⟩, hyq⟩ := hP.surj c
      rw [← hyq, coneOut_apply, cech2_apply, map_sub, map_sub, LinearMap.sub_apply,
        LinearMap.sub_apply]
      have hy : β (u1 y) (s0 n.1) = 0 := LinearMap.congr_fun h2 y
      rw [hy, hL.van0, ← hd, hL.van1]; simp
    exact Prod.ext (hL.inj0 (by rw [ha]; simp)) (hL.inj1 (by rw [hd, ha]; simp))
  exact := by
    intro w
    constructor
    · intro hw
      obtain ⟨lam, φ⟩ := w
      have H : ∀ p, β (r1 (u0 p).2) lam + φ (dP p) = 0 := fun p => by
        have := LinearMap.congr_fun hw p
        simpa [coneOut_apply, dualD, phi1_apply] using this
      let χt : (P1 × (M0 × M1)) →ₗ[R] R :=
        φ ∘ₗ LinearMap.fst R _ _ + (β.flip lam) ∘ₗ r1 ∘ₗ LinearMap.snd R _ _ ∘ₗ
          LinearMap.snd R _ _
      have hχt : ∀ p, χt (dP p, u0 p) = 0 := fun p => by
        simp only [χt, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.flip_apply]
        rw [add_comm]; exact H p
      let χ := descend hP χt hχt
      have hχ0 : ∀ m, χ (r0 m) = 0 := fun m => by
        have := descend_apply hP χt hχt (0, (m, 0))
        simp only [map_zero, cech2_apply, zero_sub, sub_zero, neg_neg] at this
        rw [this]; simp [χt]
      have hχ1 : ∀ m, χ (r1 m) = β (r1 m) (-lam) := fun m => by
        have := descend_apply hP χt hχt (0, (0, -m))
        simp only [map_zero, cech2_apply, map_neg, sub_zero, zero_sub, neg_neg] at this
        rw [this]; simp [χt]
      have hχu : ∀ y, χ (u1 y) = φ y := fun y => by
        have := descend_apply hP χt hχt (y, 0)
        simp only [map_zero, sub_zero] at this
        rw [this]; simp [χt]
      obtain ⟨a', ha'⟩ := hL.rep χ hχ0 (-lam) hχ1
      obtain ⟨n0, hn0⟩ := hL.ann0 a' (fun m => by rw [← ha', hχ0])
      obtain ⟨n1, hn1⟩ := hL.ann1 (lam + a') (fun m => by
        rw [map_add, ← ha', hχ1, map_neg, add_neg_cancel])
      refine ⟨(n0, n1), ?_⟩
      simp only [coneIn_apply, cech2_apply, hn0, hn1, add_sub_cancel_right, Prod.mk.injEq,
        true_and]
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, phi0_apply, hn0]
      rw [← ha', hχu]
    · rintro ⟨n, rfl⟩
      refine LinearMap.ext fun p => ?_
      change β (r1 (u0 p).2) (cech2 s0 s1 n) - (-(β (u1 (dP p)) (s0 n.1))) = 0
      rw [hP.comm, cech2_apply, cech2_apply, map_sub, map_sub, LinearMap.sub_apply, hL.van1,
        hL.van0]
      abel
  surj ψ := by
    obtain ⟨φ0, α, γ, hψ⟩ := hext ψ
    refine ⟨(α + γ, φ0 - (β.flip α) ∘ₗ u1), LinearMap.ext fun p => ?_⟩
    change β (r1 (u0 p).2) (α + γ) - (-(φ0 (dP p) - β (u1 (dP p)) α)) = ψ p
    rw [hψ p, hP.comm, cech2_apply, map_add, map_sub, LinearMap.sub_apply]
    ring

/-! ### The window (truncation) model -/

section Window

variable (r0 r1) {n : ℕ} (f : (Fin n → R) →ₗ[R] M01) [Module.Projective R M01]
  (hf : ∀ z, ∃ y c, z = f y - cech2 r0 r1 c)
  (M0f : Submodule R M0) (M1f : Submodule R M1)
  (hb : ∀ x ∈ fpP0 (cech2 r0 r1) f, x.2.1 ∈ M0f ∧ x.2.2 ∈ M1f)

include hf in
lemma coneOut_fp_surjective : Function.Surjective (coneOut (cech2 r0 r1) f) := fun z => by
  obtain ⟨y, c, hc⟩ := hf z
  exact ⟨(y, c), by rw [coneOut_apply, hc]⟩

/-- A section of `Rⁿ × C⁰ → C¹` (`C¹` projective). -/
def fpSec : M01 →ₗ[R] (Fin n → R) × (M0 × M1) :=
  (Module.projective_lifting_property (coneOut (cech2 r0 r1) f) LinearMap.id
    (coneOut_fp_surjective r0 r1 f hf)).choose

lemma fpSec_spec : coneOut (cech2 r0 r1) f ∘ₗ fpSec r0 r1 f hf = LinearMap.id :=
  (Module.projective_lifting_property (coneOut (cech2 r0 r1) f) LinearMap.id
    (coneOut_fp_surjective r0 r1 f hf)).choose_spec

/-- The bounded ambient module `Rⁿ × (M₀ᶠ × M₁ᶠ)`. -/
abbrev fpBox : Type u := (Fin n → R) × (M0f × M1f)

/-- The retraction of `Rⁿ × C⁰` onto the window model, `x ↦ x − σ(coneOut x)`. -/
def fpRetr : (Fin n → R) × (M0 × M1) →ₗ[R] fpP0 (cech2 r0 r1) f :=
  LinearMap.codRestrict _ (LinearMap.id - fpSec r0 r1 f hf ∘ₗ coneOut (cech2 r0 r1) f)
    (fun x => by
      simp only [fpP0, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
        LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (coneOut _ _) (fpSec r0 r1 f hf), fpSec_spec, LinearMap.id_apply,
        sub_self])

lemma fpRetr_of_mem (x : fpP0 (cech2 r0 r1) f) : fpRetr r0 r1 f hf x = x := by
  apply Subtype.ext
  simp only [fpRetr, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
  rw [show coneOut (cech2 r0 r1) f x = 0 from x.2, map_zero, sub_zero]

include hb in
/-- The window model inside the box. -/
def fpIntoBox : fpP0 (cech2 r0 r1) f →ₗ[R] fpBox M0f M1f (n := n) where
  toFun x := (x.1.1, (⟨x.1.2.1, (hb x.1 x.2).1⟩, ⟨x.1.2.2, (hb x.1 x.2).2⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The box back onto the window model. -/
def fpFromBox : fpBox M0f M1f (n := n) →ₗ[R] fpP0 (cech2 r0 r1) f :=
  fpRetr r0 r1 f hf ∘ₗ LinearMap.prodMap LinearMap.id (M0f.subtype.prodMap M1f.subtype)

lemma fpFromBox_comp : fpFromBox r0 r1 f hf M0f M1f ∘ₗ fpIntoBox r0 r1 f M0f M1f hb =
    LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp only [fpFromBox, LinearMap.comp_apply, LinearMap.id_apply]
  convert fpRetr_of_mem r0 r1 f hf x

include hf hb in
/-- **The window model is finite** when the bounds are finite. -/
theorem fp_finite_of_box [Module.Finite R M0f] [Module.Finite R M1f] :
    Module.Finite R (fpP0 (cech2 r0 r1) f) :=
  Module.Finite.of_surjective (fpFromBox r0 r1 f hf M0f M1f) (fun x =>
    ⟨fpIntoBox r0 r1 f M0f M1f hb x, by
      rw [← LinearMap.comp_apply, fpFromBox_comp, LinearMap.id_apply]⟩)

include hf hb in
/-- **The window model is projective** when the bounds are projective. -/
theorem fp_projective_of_box [Module.Projective R M0f] [Module.Projective R M1f] :
    Module.Projective R (fpP0 (cech2 r0 r1) f) :=
  Module.Projective.of_split (fpIntoBox r0 r1 f M0f M1f hb) (fpFromBox r0 r1 f hf M0f M1f)
    (fpFromBox_comp r0 r1 f hf M0f M1f hb)

include hf hb in
/-- **Degree-zero functionals on the window model extend**, when the functionals on the bounds
are residue functionals. -/
theorem fp_hext (hA : ∀ ψ0 : Module.Dual R M0f, ∃ α : N01, ∀ m : M0f, ψ0 m = β (r0 m) α)
    (hB : ∀ ψ1 : Module.Dual R M1f, ∃ γ : N01, ∀ m : M1f, ψ1 m = β (r1 m) γ)
    (ψ : Module.Dual R (fpP0 (cech2 r0 r1) f)) :
    ∃ φ : Module.Dual R (Fin n → R), ∃ α γ : N01, ∀ p, ψ p =
      φ (fpD (cech2 r0 r1) f p) + β (r0 (fpU0 (cech2 r0 r1) f p).1) α +
        β (r1 (fpU0 (cech2 r0 r1) f p).2) γ := by
  let Ψ := ψ ∘ₗ fpFromBox r0 r1 f hf M0f M1f
  obtain ⟨α, hα⟩ := hA (Ψ ∘ₗ LinearMap.inr R _ _ ∘ₗ LinearMap.inl R _ _)
  obtain ⟨γ, hγ⟩ := hB (Ψ ∘ₗ LinearMap.inr R _ _ ∘ₗ LinearMap.inr R _ _)
  refine ⟨Ψ ∘ₗ LinearMap.inl R _ _, α, γ, fun p => ?_⟩
  have hp : ψ p = Ψ (fpIntoBox r0 r1 f M0f M1f hb p) := by
    simp only [Ψ, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (fpFromBox r0 r1 f hf M0f M1f), fpFromBox_comp, LinearMap.id_apply]
  have hsplit : fpIntoBox r0 r1 f M0f M1f hb p =
      LinearMap.inl R _ _ p.1.1 + LinearMap.inr R _ _ (LinearMap.inl R _ _
        ⟨p.1.2.1, (hb p.1 p.2).1⟩) + LinearMap.inr R _ _ (LinearMap.inr R _ _
          ⟨p.1.2.2, (hb p.1 p.2).2⟩) := by
    ext <;> simp [fpIntoBox]
  rw [hp, hsplit, map_add, map_add]
  have h1 := hα ⟨p.1.2.1, (hb p.1 p.2).1⟩
  have h2 := hγ ⟨p.1.2.2, (hb p.1 p.2).2⟩
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2]
  rfl

end Window

end ArithCoh.Deligne
