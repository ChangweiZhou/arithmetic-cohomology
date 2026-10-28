import RequestProject.Deligne.ComplexSES
import RequestProject.Deligne.UniversalModel

/-!
# Two-chart Čech data: base change, `M(−D) → M → M|_D`, compatible models (D4b-1)

Over any commutative ring `R`. A line bundle `M` on a relative curve covered by two affine opens
`U₀`, `U₁` has the Čech complex

  `cech2 r₀ r₁ : M(U₀) × M(U₁) → M(U₀₁)`, `(m₀, m₁) ↦ r₁ m₁ − r₀ m₀`.

`CurveCoherence.lean` (D1e) shows that this is the actual `R`-linear Čech complex for a two-open
affine cover, via `z1Equiv`. This file works with that complex.

* **Base change** (`cech2_baseChange`). The Čech complex of the base-changed data
  `(S ⊗ M(U₀), S ⊗ M(U₁), S ⊗ M(U₀₁))` is the base change of the Čech complex, through
  `S ⊗ (M₀ × M₁) ≅ (S ⊗ M₀) × (S ⊗ M₁)`. For affine charts, sections of the pulled-back sheaf
  over `Uᵢ ×_R S` are `S ⊗_R M(Uᵢ)`, so this is the Čech form of the base change of
  `Rf_* M`.
* **Fibre-product models** (`fpP0`, `fp_isQIso`, `fp_flat`, `fp_finite`, `fp_projective`). They
  generalize D1d's Mumford model to any `f : Rⁿ → C¹` with `C¹ = im f + im d`.
* **`M(−D) → M → M|_D`** (Deligne §7.1, the divisor case). Let `D = V(f) ⊂ U₀` be D3's
  `EffDiv` in the chart ring `A₀`, missing `U₁`. Then:
  - `M(−D)` has Čech data `(ker(M₀ → M₀|_D), M₁, M₀₁)`;
  - `cechSES0`: the Čech complexes form a termwise exact sequence
    `0 → C(M(−D)) → C(M) → (M|_D → 0) → 0`;
  - `fp_ses`: the same `f`, chosen for `M(−D)`, gives models of `C(M(−D))` and `C(M)` that form
    a termwise exact sequence `0 → P' → P → (M|_D → 0) → 0`;
  - **`twoChart_detDivisor`**: D4a's `detDivisor` then gives
    `det P ≃ det P' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)` on the actual Čech models. This is
    `det Rf_*(M) ⊗ det Rf_*(M(−D))^{-1} ≅ det 𝒪_D ⊗ ⟨𝒪(D), M⟩`.

**Reuse.** D1d (`coneOut`, `IsQIso`, `flat_of_shortExact`, `IsQIso.baseChange_of_flat`); D1a
(`ShortExact`); D3 (`EffDiv`, `pairing`); D4a (`detDivisor`).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

/-! ### The two-chart Čech complex and its base change -/

section Cech2

variable {M0 M1 M01 : Type u} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  [AddCommGroup M01] [Module R M01]

/-- **The Čech complex of a two-chart datum**: `(m₀, m₁) ↦ r₁ m₁ − r₀ m₀`. -/
def cech2 (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) : M0 × M1 →ₗ[R] M01 :=
  r1 ∘ₗ LinearMap.snd R M0 M1 - r0 ∘ₗ LinearMap.fst R M0 M1

@[simp] lemma cech2_apply (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) (m : M0 × M1) :
    cech2 r0 r1 m = r1 m.2 - r0 m.1 := rfl

variable (S : Type u) [CommRing S] [Algebra R S]

/-- **Base change of the Čech complex**: the Čech complex of the base-changed datum is the base
change of the Čech complex. -/
theorem cech2_baseChange (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) :
    (cech2 r0 r1).baseChange S =
      cech2 (r0.baseChange S) (r1.baseChange S) ∘ₗ
        (TensorProduct.prodRight R S S M0 M1).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [tmul_sub]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Cech2

/-! ### Fibre-product models for a given `f` -/

section FP

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  (dC : C0 →ₗ[R] C1) {n : ℕ} (f : (Fin n → R) →ₗ[R] C1)

/-- The fibre product `Rⁿ ×_{C¹} C⁰`. -/
def fpP0 : Submodule R ((Fin n → R) × C0) := LinearMap.ker (coneOut dC f)

/-- The model differential `P⁰ → Rⁿ`. -/
def fpD : fpP0 dC f →ₗ[R] (Fin n → R) := LinearMap.fst R _ _ ∘ₗ (fpP0 dC f).subtype

/-- The model map `P⁰ → C⁰`. -/
def fpU0 : fpP0 dC f →ₗ[R] C0 := LinearMap.snd R _ _ ∘ₗ (fpP0 dC f).subtype

/-- **The fibre product is a model** when `C¹ = im f + im d`. -/
theorem fp_isQIso (hf : ∀ z, ∃ y c, z = f y - dC c) : IsQIso (fpD dC f) dC (fpU0 dC f) f where
  inj x y h := Subtype.ext (by simpa [fpD, fpU0, Prod.ext_iff] using h)
  exact := by
    intro w
    constructor
    · intro hw
      exact ⟨⟨w, hw⟩, by ext <;> rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2
  surj z := by
    obtain ⟨y, c, hc⟩ := hf z
    exact ⟨(y, c), by simp [hc]⟩

theorem fp_flat [Module.Flat R C0] [Module.Flat R C1] (hf : ∀ z, ∃ y c, z = f y - dC c) :
    Module.Flat R (fpP0 dC f) :=
  flat_of_shortExact (fp_isQIso dC f hf)

theorem fp_finite [IsNoetherianRing R] [Module.Finite R (LinearMap.ker dC)] :
    Module.Finite R (fpP0 dC f) := by
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (fpD dC f) (IsNoetherian.noetherian _) ?_
  let φ : LinearMap.ker dC →ₗ[R] fpP0 dC f :=
    LinearMap.codRestrict _ (LinearMap.inr R _ C0 ∘ₗ (LinearMap.ker dC).subtype) (fun c => by
      simp [fpP0, c.2])
  have : ⊤ ⊓ LinearMap.ker (fpD dC f) = (⊤ : Submodule R (LinearMap.ker dC)).map φ := by
    ext x
    simp only [top_inf_eq, LinearMap.mem_ker, Submodule.map_top, LinearMap.mem_range]
    constructor
    · intro hx
      have hx2 : x.1.2 ∈ LinearMap.ker dC := by
        have h := x.2
        simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h
        simp only [fpD, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] at hx
        rw [hx, map_zero, zero_sub, neg_eq_zero] at h
        exact h
      refine ⟨⟨x.1.2, hx2⟩, Subtype.ext ?_⟩
      simp only [fpD, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] at hx
      ext
      · simp [φ, hx]
      · simp [φ]
    · rintro ⟨c, rfl⟩
      simp [φ, fpD]
  rw [this]
  exact Submodule.FG.map _ (Module.finite_def.mp inferInstance)

theorem fp_projective [IsNoetherianRing R] [Module.Finite R (LinearMap.ker dC)]
    [Module.Flat R C0] [Module.Flat R C1] (hf : ∀ z, ∃ y c, z = f y - dC c) :
    Module.Projective R (fpP0 dC f) := by
  haveI := fp_flat dC f hf
  haveI := fp_finite dC f
  haveI : Module.FinitePresentation R (fpP0 dC f) := Module.finitePresentation_of_finite R _
  exact Module.Flat.projective_of_finitePresentation

/-- Generators of `H¹`, lifted: some `f : Rⁿ → C¹` with `C¹ = im f + im d`. -/
theorem exists_fp_gen [Module.Finite R (C1 ⧸ LinearMap.range dC)] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] C1), ∀ z, ∃ y c, z = f y - dC c := by
  refine ⟨mumN dC, mumF dC, fun z => ?_⟩
  obtain ⟨y, hy⟩ := mumG_surjective dC ((LinearMap.range dC).mkQ z)
  have := LinearMap.congr_fun (mumF_spec dC) y
  rw [LinearMap.comp_apply, hy, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨y, c, by rw [hc]; abel⟩

end FP

/-! ### The divisor sequence `0 → C(M(−D)) → C(M) → M|_D → 0` -/

section Divisor

variable {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module A0 M0] [Module R M0] [IsScalarTower R A0 M0]
  [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
  (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01)

/-- The restriction `M(U₀) → M|_D = 𝒪_D ⊗ M(U₀)`, `m ↦ 1 ⊗ m`. -/
def resD : M0 →ₗ[R] (A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0 :=
  (TensorProduct.mk A0 (A0 ⧸ Ideal.span {D.f}) M0 1).restrictScalars R

lemma resD_surjective : Function.Surjective (resD (R := R) D (M0 := M0)) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp [resD]⟩
  | tmul a m =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a • m, ?_⟩
    change (1 : A0 ⧸ Ideal.span {D.f}) ⊗ₜ[A0] (a • m) = _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- `M(−D)(U₀) = ker(M(U₀) → M|_D)`. -/
abbrev twist0 : Submodule R M0 := LinearMap.ker (resD (R := R) D (M0 := M0))

/-- The Čech complex of `M(−D)`: data `(ker(M₀ → M|_D), M₁, M₀₁)`. -/
abbrev cechTw : twist0 (R := R) D (M0 := M0) × M1 →ₗ[R] M01 :=
  cech2 (r0 ∘ₗ (twist0 (R := R) D (M0 := M0)).subtype) r1

/-- Degree 0 of `C(M(−D)) → C(M)`. -/
def incl0 : twist0 (R := R) D (M0 := M0) × M1 →ₗ[R] M0 × M1 :=
  LinearMap.prodMap (twist0 (R := R) D (M0 := M0)).subtype LinearMap.id

/-- Degree 0 of `C(M) → M|_D`. -/
def proj0 : M0 × M1 →ₗ[R] (A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0 :=
  resD (R := R) D ∘ₗ LinearMap.fst R M0 M1

lemma cech2_incl0 (x : twist0 (R := R) D (M0 := M0) × M1) :
    cech2 r0 r1 (incl0 D x) = cechTw D r0 r1 x := rfl

/-- **The Čech sequence in degree 0** is exact: `0 → C⁰(M(−D)) → C⁰(M) → M|_D → 0`. -/
theorem cechSES0_exact : Function.Exact (incl0 (R := R) D (M0 := M0) (M1 := M1))
    (proj0 (R := R) D (M0 := M0) (M1 := M1)) := by
  intro x
  constructor
  · intro hx
    exact ⟨(⟨x.1, hx⟩, x.2), rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.1.2

/-! #### Compatible models -/

variable {n : ℕ} (f : (Fin n → R) →ₗ[R] M01)

/-- The model of `C(M(−D))` maps into the model of `C(M)`. -/
def fpIncl : fpP0 (cechTw (R := R) D r0 r1) f →ₗ[R] fpP0 (cech2 r0 r1) f :=
  LinearMap.codRestrict _ (LinearMap.prodMap LinearMap.id (incl0 D) ∘ₗ
    (fpP0 (cechTw (R := R) D r0 r1) f).subtype) (fun x => by
      have h := x.2
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h ⊢
      exact h)

/-- The model of `C(M)` maps onto `M|_D`. -/
def fpProj : fpP0 (cech2 r0 r1) f →ₗ[R] (A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0 :=
  proj0 D ∘ₗ LinearMap.snd R _ _ ∘ₗ (fpP0 (cech2 r0 r1) f).subtype

variable [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
  [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]

/-- **The models form a short exact sequence** `0 → P'⁰ → P⁰ → M|_D → 0`, when `f` lifts
generators of `H¹(M(−D))`. -/
theorem fp_ses (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) :
    ShortExact (fpIncl D r0 r1 f) (fpProj D r0 r1 f) where
  inj x y h := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [fpIncl, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply, Submodule.subtype_apply, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    simp only [incl0, LinearMap.prodMap_apply, Submodule.subtype_apply, LinearMap.id_apply,
      Prod.mk.injEq] at h2
    exact Prod.ext h1 (Prod.ext (Subtype.ext h2.1) h2.2)
  exact := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨y, c⟩, hc⟩ := x
      have hc0 : c.1 ∈ twist0 (R := R) D (M0 := M0) := hx
      refine ⟨⟨(y, (⟨c.1, hc0⟩, c.2)), ?_⟩, rfl⟩
      have h := hc
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h ⊢
      exact h
    · rintro ⟨x', rfl⟩
      exact x'.1.2.1.2
  surj q := by
    obtain ⟨m, rfl⟩ := resD_surjective D q
    obtain ⟨y, c', hc'⟩ := hf (cech2 r0 r1 (m, 0))
    refine ⟨⟨(y, (m, 0) + incl0 D c'), ?_⟩, ?_⟩
    · simp only [fpP0, LinearMap.mem_ker, coneOut_apply, map_add, cech2_incl0]
      rw [hc']; abel
    · change resD D ((m, 0) + incl0 D c').1 = resD D m
      simp only [Prod.fst_add, map_add]
      rw [show (incl0 (R := R) D c').1 = (c'.1 : M0) from rfl, c'.1.2, add_zero]

/-- The degree-one sequence `0 → Rⁿ → Rⁿ → 0 → 0`. -/
lemma ses1 : ShortExact (LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R))
    (0 : (Fin n → R) →ₗ[R] PUnit.{u + 1}) where
  inj := Function.injective_id
  exact := by
    intro x
    simp only [LinearMap.zero_apply, true_iff]
    exact ⟨x, rfl⟩
  surj := fun _ => ⟨0, rfl⟩

/-- **(7.2.1) for `𝒪(D)` on the actual two-chart models**:
`det P ≃ det P' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`, where `P`, `P'` are the compatible models of
`C(M)` and `C(M(−D))`. -/
def twoChart_detDivisor (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) {a0 : ℕ}
    (hA0 : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) a0)
    (hM : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0) D.deg) :
    detCx (R := R) (fpP0 (cech2 r0 r1) f) (Fin n → R) (a0 + D.deg) (n + 0) ≃ₗ[R]
      detCx (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) (Fin n → R) a0 n ⊗[R]
        (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}) ⊗[R] D.pairing M0) :=
  detDivisor D (fp_ses D r0 r1 f hf) ses1 hA0 (hasRank_finFun' n) hM
where
  hasRank_finFun' (n : ℕ) : HasRank (R := R) (Fin n → R) n := fun p => by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
    rw [rankAtStalk_eq_finrank_of_free]; simp

end Divisor

end ArithCoh.Deligne
