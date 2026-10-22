module

public import RequestProject.Arith.RealChar
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The compact arithmetic cone of a two-term complex (AC5, AC6, AC7)

Let `P• = [P₀ --d--> P₁]` be a two-term complex of abelian groups (`ℤ`-modules).  For modules over
a ring `R` (e.g. `𝓞_K`) apply everything to the underlying `ℤ`-linear map.  The *compact cone*
`Ccmp(P) = Cone(P• → P•_ℝ)[-1]` is the complex

  `Ccmp⁰ = P₀  --δ⁰-->  Ccmp¹ = P₁ × P₀_ℝ  --δ¹-->  Ccmp² = P₁_ℝ`,
  `δ⁰ p = (d p, ι p)`,     `δ¹ (q, x) = ι q - d_ℝ x`,

(one sign convention, used everywhere), with `P₀, P₁` discrete and `P_ℝ = ℝ ⊗[ℤ] P` carrying its
module topology.  Its cohomology groups are defined from this complex:

  `H⁰_cmp = ker δ⁰`,  `H¹_cmp = ker δ¹ / im δ⁰` (subquotient topology),
  `H²_cmp = P₁_ℝ / im δ¹` (quotient topology).

With `A = ker d`, `B = coker d`, `T = torsion B`, `F = B / T` we prove:

* **AC5** `compactCone_h0`: `H⁰_cmp = 0` (for `P₀` torsion-free);
* **AC6** `compactCone_h1_exact`: a canonical short exact sequence
  `0 → A_ℝ / A → H¹_cmp → T → 0` (no splitting is chosen, `B` is not replaced by `F`);
* **AC7** `compactCone_h2`: `H²_cmp ≃ F_ℝ / F`.

AC6 and AC7 hold for arbitrary abelian groups `P₀, P₁`: the only input is flatness of `ℝ` over `ℤ`
and right exactness of `ℝ ⊗[ℤ] -`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-! ### Torsion and realification -/

section Torsion

variable {B : Type*} [AddCommGroup B]

/-- `1 ⊗ b = 0` in `ℝ ⊗[ℤ] B` exactly when `b` is torsion. -/
theorem realify_eq_zero_iff (b : B) : realify B b = 0 ↔ b ∈ Submodule.torsion ℤ B := by
  constructor
  · intro h
    by_contra hb
    have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ B b) := by
      rw [injective_iff_map_eq_zero]
      intro n hn
      by_contra hn0
      exact hb (Submodule.mem_torsion_iff _ |>.2
        ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, by simpa using hn⟩)
    have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) _ hinj
    have h3 : (LinearMap.lTensor ℝ (LinearMap.toSpanSingleton ℤ B b)) ((1 : ℝ) ⊗ₜ (1 : ℤ)) =
        (LinearMap.lTensor ℝ (LinearMap.toSpanSingleton ℤ B b)) 0 := by
      simpa [realify] using h
    have h5 := congrArg (TensorProduct.rid ℤ ℝ) (h2 h3)
    simp at h5
  · intro h
    obtain ⟨⟨n, hn⟩, hnb⟩ := (Submodule.mem_torsion_iff _).1 h
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    simp only [realify_apply]
    have : (1 : ℝ) = n • (1 / (n : ℝ)) := by
      rw [zsmul_eq_mul]; field_simp
    rw [this, TensorProduct.smul_tmul]
    simp only [Submonoid.mk_smul] at hnb
    rw [hnb, TensorProduct.tmul_zero]

lemma mem_torsion_int_iff (b : B) : b ∈ Submodule.torsion ℤ B ↔ ∃ n : ℤ, n ≠ 0 ∧ n • b = 0 := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩; exact ⟨n, nonZeroDivisors.ne_zero hn, h⟩
  · rintro ⟨n, hn, h⟩; exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, h⟩

end Torsion

/-! ### The cone -/

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)

/-- `δ⁰ : P₀ → P₁ × P₀_ℝ`, `p ↦ (d p, ι p)`. -/
def compactConeD0 : P0 →ₗ[ℤ] P1 × (ℝ ⊗[ℤ] P0) := d.prod (realify P0)

/-- `δ¹ : P₁ × P₀_ℝ → P₁_ℝ`, `(q, x) ↦ ι q - d_ℝ x`. -/
def compactConeD1 : P1 × (ℝ ⊗[ℤ] P0) →ₗ[ℤ] ℝ ⊗[ℤ] P1 :=
  (realify P1).coprod (-((realMap d).restrictScalars ℤ))

@[simp] lemma compactConeD0_apply (p : P0) : compactConeD0 d p = (d p, realify P0 p) := rfl

@[simp] lemma compactConeD1_apply (q : P1) (x : ℝ ⊗[ℤ] P0) :
    compactConeD1 d (q, x) = realify P1 q - realMap d x := by
  simp [compactConeD1, sub_eq_add_neg]

/-- `δ¹ ∘ δ⁰ = 0`. -/
theorem compactConeD1_comp_compactConeD0 : compactConeD1 d ∘ₗ compactConeD0 d = 0 := by
  ext p; simp

lemma compactConeD1_compactConeD0 (p : P0) : compactConeD1 d (compactConeD0 d p) = 0 := by
  simp

/-- `H⁰_cmp(P) = ker δ⁰`. -/
abbrev H0cmp : Submodule ℤ P0 := LinearMap.ker (compactConeD0 d)

/-- The cocycles `Z¹ = ker δ¹ ⊆ P₁ × P₀_ℝ`. -/
abbrev Z1cmp : Submodule ℤ (P1 × (ℝ ⊗[ℤ] P0)) := LinearMap.ker (compactConeD1 d)

lemma mem_Z1cmp (q : P1) (x : ℝ ⊗[ℤ] P0) :
    (q, x) ∈ Z1cmp d ↔ realify P1 q = realMap d x := by
  simp [sub_eq_zero]

/-- `δ⁰` as a map into the cocycles. -/
def compactConeD0Z : P0 →ₗ[ℤ] Z1cmp d :=
  (compactConeD0 d).codRestrict (Z1cmp d) (fun p => compactConeD1_compactConeD0 d p)

/-- The coboundaries `B¹ = im δ⁰ ⊆ Z¹`. -/
abbrev B1cmp : Submodule ℤ (Z1cmp d) := LinearMap.range (compactConeD0Z d)

/-- `H¹_cmp(P) = ker δ¹ / im δ⁰`. -/
abbrev H1cmp : Type _ := Z1cmp d ⧸ B1cmp d

/-- `H²_cmp(P) = P₁_ℝ / im δ¹`. -/
abbrev H2cmp : Type _ := (ℝ ⊗[ℤ] P1) ⧸ LinearMap.range (compactConeD1 d)

/-! ### AC5 -/

/-- **AC5.** `H⁰_cmp(P) = 0` when `P₀` is torsion-free (e.g. a lattice). -/
theorem compactCone_h0 [Module.IsTorsionFree ℤ P0] : H0cmp d = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  simp only [LinearMap.mem_ker, compactConeD0_apply, Prod.mk_eq_zero] at hp
  have ht := (realify_eq_zero_iff p).1 hp.2
  obtain ⟨n, hn, hnp⟩ := (mem_torsion_int_iff p).1 ht
  exact (Submodule.mem_bot ℤ).2 ((smul_eq_zero.1 hnp).resolve_left hn)

/-! ### AC6 -/

/-- The kernel `A = ker d`. -/
abbrev kerD : Submodule ℤ P0 := LinearMap.ker d

/-- The torsion `T` of the cokernel `B = P₁ / d P₀`. -/
abbrev torCoker : Submodule ℤ (P1 ⧸ LinearMap.range d) :=
  Submodule.torsion ℤ (P1 ⧸ LinearMap.range d)

/-- The inclusion `A_ℝ → P₀_ℝ` (injective by flatness of `ℝ`). -/
abbrev kerInclR : ℝ ⊗[ℤ] kerD d →ₗ[ℝ] ℝ ⊗[ℤ] P0 := realMap (kerD d).subtype

lemma kerInclR_injective : Function.Injective (kerInclR d) := by
  rw [show ⇑(kerInclR d) = ⇑((kerD d).subtype.lTensor ℝ) from
    LinearMap.baseChange_eq_ltensor _]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)

/-- `ker (d_ℝ) = A_ℝ` (flatness of `ℝ`). -/
lemma ker_realMap_eq_range : LinearMap.ker (realMap d) = LinearMap.range (kerInclR d) := by
  have hex := Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map d)
  ext x
  constructor
  · intro hx
    have : (d.lTensor ℝ) x = 0 := by
      rw [← LinearMap.baseChange_eq_ltensor]; exact hx
    obtain ⟨z, hz⟩ := (hex x).1 this
    exact ⟨z, by rw [LinearMap.baseChange_eq_ltensor]; exact hz⟩
  · rintro ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      LinearMap.comp_ker_subtype, LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- `A_ℝ → Z¹`, `z ↦ (0, z)`. -/
def h1InclZ : ℝ ⊗[ℤ] kerD d →ₗ[ℤ] Z1cmp d :=
  (LinearMap.inr ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ (kerInclR d).restrictScalars ℤ).codRestrict (Z1cmp d)
    (fun z => by
      have : realMap d (kerInclR d z) = 0 := by
        have h := LinearMap.mem_range_self (kerInclR d) z
        rw [← ker_realMap_eq_range] at h
        exact h
      simp [this])

@[simp] lemma h1InclZ_coe (z : ℝ ⊗[ℤ] kerD d) :
    (h1InclZ d z : P1 × (ℝ ⊗[ℤ] P0)) = (0, kerInclR d z) := rfl

/-- **AC6, first map.** `A_ℝ / A → H¹_cmp`, `[z] ↦ [(0, z)]`. -/
def h1Incl : Torus (kerD d) →ₗ[ℤ] H1cmp d :=
  (LinearMap.range (realify (kerD d))).liftQ ((B1cmp d).mkQ ∘ₗ h1InclZ d) (by
    rintro _ ⟨a, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨a, Subtype.ext ?_⟩
    show ((d a, realify P0 a) : P1 × _) = (0, realMap (kerD d).subtype (realify _ a))
    have ha : d a = 0 := a.2
    rw [ha, realMap_realify]
    rfl)

/-- `Z¹ → T`, `(q, x) ↦ [q]`; the class is torsion because `ι q = d_ℝ x`. -/
def h1ProjZ : Z1cmp d →ₗ[ℤ] torCoker d :=
  ((LinearMap.range d).mkQ ∘ₗ LinearMap.fst ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ (Z1cmp d).subtype).codRestrict
    (torCoker d) (by
      rintro ⟨⟨q, x⟩, hqx⟩
      rw [mem_Z1cmp] at hqx
      rw [← realify_eq_zero_iff]
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, Submodule.mkQ_apply]
      have h1 : realify _ (Submodule.Quotient.mk (p := LinearMap.range d) q) =
          realMap (LinearMap.range d).mkQ (realify P1 q) := by simp
      rw [h1, hqx, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        show (LinearMap.range d).mkQ ∘ₗ d = 0 by ext p; simp, LinearMap.baseChange_zero,
        LinearMap.zero_apply])

@[simp] lemma h1ProjZ_coe (z : Z1cmp d) :
    (h1ProjZ d z : P1 ⧸ LinearMap.range d) = Submodule.Quotient.mk z.1.1 := rfl

/-- **AC6, second map.** `H¹_cmp → T`, `[(q, x)] ↦ [q]`. -/
def h1Proj : H1cmp d →ₗ[ℤ] torCoker d :=
  (B1cmp d).liftQ (h1ProjZ d) (by
    rintro _ ⟨p, rfl⟩
    show h1ProjZ d (compactConeD0Z d p) = 0
    apply Subtype.ext
    show Submodule.Quotient.mk (d p) = (0 : P1 ⧸ LinearMap.range d)
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d p))

lemma h1Proj_mk (z : Z1cmp d) :
    h1Proj d (Submodule.Quotient.mk z) = h1ProjZ d z := rfl

lemma h1Incl_mk (z : ℝ ⊗[ℤ] kerD d) :
    h1Incl d (Submodule.Quotient.mk z) = Submodule.Quotient.mk (h1InclZ d z) := rfl

/-- **AC6 (canonical extension).** For an arbitrary two-term complex `d : P₀ → P₁` of abelian
groups, with `A = ker d` and `T = torsion (coker d)`, the sequence

  `0 → A_ℝ / A --h1Incl--> H¹_cmp(P) --h1Proj--> T → 0`

is exact: `h1Incl` is injective, `ker h1Proj = im h1Incl`, and `h1Proj` is surjective.  Both maps
are canonical (no splitting is chosen). -/
theorem compactCone_h1_exact :
    Function.Injective (h1Incl d) ∧ Function.Exact (h1Incl d) (h1Proj d) ∧
      Function.Surjective (h1Proj d) := by
  refine ⟨?_, ?_, ?_⟩
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
    rw [LinearMap.mem_ker, h1Incl_mk, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨p, hp⟩ := hy
    have hp' := congrArg Subtype.val hp
    simp only [compactConeD0Z, LinearMap.codRestrict_apply, compactConeD0_apply, h1InclZ_coe,
      Prod.mk.injEq] at hp'
    obtain ⟨hdp, hx⟩ := hp'
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨p, hdp⟩, kerInclR_injective d ?_⟩
    rw [realMap_realify]
    exact hx
  · -- exactness in the middle
    rw [LinearMap.exact_iff]
    ext y
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
    obtain ⟨⟨q, x⟩, hqx⟩ := z
    constructor
    · intro hy
      rw [LinearMap.mem_ker, h1Proj_mk] at hy
      have hq : Submodule.Quotient.mk (p := LinearMap.range d) q = 0 :=
        congrArg Subtype.val hy
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨p, rfl⟩ := hq
      rw [mem_Z1cmp] at hqx
      have hker : x - realify P0 p ∈ LinearMap.ker (realMap d) := by
        rw [LinearMap.mem_ker, map_sub, realMap_realify, ← hqx, sub_self]
      rw [ker_realMap_eq_range] at hker
      obtain ⟨w, hw⟩ := hker
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      rw [h1Incl_mk, Submodule.Quotient.eq]
      refine ⟨-p, Subtype.ext ?_⟩
      simp only [compactConeD0Z, map_neg,
        Submodule.coe_sub, h1InclZ_coe, hw]
      ext <;> simp
    · rintro ⟨w, hw⟩
      rw [← hw]
      induction w using Submodule.Quotient.induction_on with
      | _ w =>
      rw [LinearMap.mem_ker, h1Incl_mk, h1Proj_mk]
      apply Subtype.ext
      show Submodule.Quotient.mk (0 : P1) = (0 : P1 ⧸ LinearMap.range d)
      exact Submodule.Quotient.mk_zero _
  · -- surjectivity
    rintro ⟨t, ht⟩
    induction t using Submodule.Quotient.induction_on with
    | _ q =>
    obtain ⟨n, hn, hnq⟩ := (mem_torsion_int_iff _).1 ht
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnq
    obtain ⟨p, hp⟩ := hnq
    have hmem : (q, (1 / (n : ℝ)) • realify P0 p) ∈ Z1cmp d := by
      rw [mem_Z1cmp, map_smul, realMap_realify, hp, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      rw [show 1 / (n : ℝ) * n = 1 by field_simp, one_smul]
    exact ⟨Submodule.Quotient.mk ⟨_, hmem⟩, rfl⟩

/-! ### AC7 -/

/-- The free quotient `F = B / T` of the cokernel. -/
abbrev FreeCoker : Type _ := (P1 ⧸ LinearMap.range d) ⧸ torCoker d

/-- The projection `P₁ → F`. -/
abbrev piF : P1 →ₗ[ℤ] FreeCoker d := (torCoker d).mkQ ∘ₗ (LinearMap.range d).mkQ

lemma piF_surjective : Function.Surjective (piF d) :=
  (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)

/-- `ker (π_F)_ℝ = im d_ℝ` (right exactness of `ℝ ⊗ -` and `ℝ ⊗ T = 0`). -/
lemma ker_realMap_piF_le : LinearMap.ker (realMap (piF d)) ≤ LinearMap.range (realMap d) := by
  have hex := lTensor_exact ℝ (LinearMap.exact_subtype_ker_map (piF d)) (piF_surjective d)
  intro y hy
  have hy' : (piF d).lTensor ℝ y = 0 := by rw [← LinearMap.baseChange_eq_ltensor]; exact hy
  obtain ⟨z, rfl⟩ := (hex y).1 hy'
  clear hy hy'
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    obtain ⟨k, hk⟩ := k
    have hk' : Submodule.Quotient.mk (p := LinearMap.range d) k ∈ torCoker d := by
      simpa [Submodule.Quotient.mk_eq_zero] using hk
    obtain ⟨n, hn, hnk⟩ := (mem_torsion_int_iff _).1 hk'
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnk
    obtain ⟨p, hp⟩ := hnk
    refine ⟨(r / n) ⊗ₜ p, ?_⟩
    simp only [LinearMap.baseChange_tmul, hp, LinearMap.lTensor_tmul, Submodule.coe_subtype]
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul]
    congr 1; field_simp
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- The comparison map `H²_cmp → F_ℝ / F`, `[y] ↦ [(π_F)_ℝ y]`. -/
def h2Map : H2cmp d →ₗ[ℤ] Torus (FreeCoker d) :=
  (LinearMap.range (compactConeD1 d)).liftQ
    ((LinearMap.range (realify (FreeCoker d))).mkQ ∘ₗ (realMap (piF d)).restrictScalars ℤ) (by
      rintro _ ⟨⟨q, x⟩, rfl⟩
      have hpd : piF d ∘ₗ d = 0 := LinearMap.ext fun p => by
        show (torCoker d).mkQ ((LinearMap.range d).mkQ (d p)) = 0
        rw [Submodule.mkQ_apply (LinearMap.range d),
          (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d p), map_zero]
      have : realMap (piF d) (realMap d x) = 0 := by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hpd, LinearMap.baseChange_zero,
          LinearMap.zero_apply]
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply, compactConeD1_apply,
        map_sub, realMap_realify, this, sub_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _)

lemma h2Map_mk (y : ℝ ⊗[ℤ] P1) :
    h2Map d (Submodule.Quotient.mk y) = Submodule.Quotient.mk (realMap (piF d) y) := rfl

lemma h2Map_bijective : Function.Bijective (h2Map d) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    induction w using Submodule.Quotient.induction_on with
    | _ y =>
    rw [LinearMap.mem_ker, h2Map_mk, Submodule.Quotient.mk_eq_zero] at hw
    obtain ⟨f, hf⟩ := hw
    obtain ⟨q, rfl⟩ := piF_surjective d f
    have hker : y - realify P1 q ∈ LinearMap.ker (realMap (piF d)) := by
      rw [LinearMap.mem_ker, map_sub, realMap_realify, hf, sub_self]
    obtain ⟨x, hx⟩ := ker_realMap_piF_le d hker
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine ⟨(q, -x), ?_⟩
    rw [compactConeD1_apply, map_neg, hx]
    abel
  · intro w
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective ℝ (piF_surjective d) z
    exact ⟨Submodule.Quotient.mk y, by rw [h2Map_mk, LinearMap.baseChange_eq_ltensor]⟩

/-- **AC7.** For an arbitrary two-term complex `d : P₀ → P₁` of abelian groups,
`H²_cmp(P) ≃ F_ℝ / F` where `F = coker d / torsion`, via `[y] ↦ [(π_F)_ℝ y]`. -/
def compactCone_h2 : H2cmp d ≃ₗ[ℤ] Torus (FreeCoker d) :=
  LinearEquiv.ofBijective (h2Map d) (h2Map_bijective d)

end ArithCoh
