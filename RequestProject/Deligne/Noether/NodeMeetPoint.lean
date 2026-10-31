import RequestProject.Deligne.Noether.FibreChainForm
import RequestProject.Deligne.Noether.FibreStalkBridge
import RequestProject.Deligne.Noether.NodeBranchSingular

/-! # Meeting points of two vertical components

* `meet_dim_two_isClosed`: a point on two distinct codimension-one closures has
  `dim 𝒪_{X,x} = 2` and is closed (stalk dims `≤ 2`).
* `nodePi C x ϖ`: the image of `ϖ ∈ 𝓞_K` in `𝒪_{X,x}`; `nodePi_ne_zero` (flatness),
  `nodePi_mem` (`π ∈ I_p` for `p ⤳ x` over `v ∋ ϖ`).
* `natCard_residue_eq_of_surjective`: `#κ` is preserved by surjective local maps.
* `residue_card_eq_pow`: `#κ(x) = q_v^d`, `d ≥ 1`, for `x` over `v` with finite `κ(x)`.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- **A meeting point is closed, of dimension 2.** Stalk dims `≤ 2`, `p ≠ q` codimension one,
`p, q ⤳ x`: `dim 𝒪_{X,x} = 2` and `{x}` is closed. -/
theorem meet_dim_two_isClosed (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x p q : C.X) (hpx : p ⤳ x) (hqx : q ⤳ x) (hpq : p ≠ q)
    (hp1 : ringKrullDim (C.X.presheaf.stalk p) = 1)
    (hq1 : ringKrullDim (C.X.presheaf.stalk q) = 1) :
    ringKrullDim (C.X.presheaf.stalk x) = 2 ∧ IsClosed ({x} : Set C.X) := by
  haveI := curve_isLocallyNoetherian C
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : C.X.Opens) from trivial)
  let U' : C.X.affineOpens := ⟨U, hU⟩
  obtain ⟨hPp, hPh⟩ := closureIdealAt_prime_height U' x hxU p hpx hp1
  obtain ⟨hQp, hQh⟩ := closureIdealAt_prime_height U' x hxU q hqx hq1
  have hne := closureIdealAt_ne U' x hxU p q hpx hqx hpq
  have hPm : closureIdealAt U' x hxU p < maximalIdeal (C.X.presheaf.stalk x) := by
    refine lt_of_le_of_ne (le_maximalIdeal hPp.ne_top) fun h => hne ?_
    refine (eq_of_le_of_height_eq_one (A := C.X.presheaf.stalk x) ?_ hQh hPh).symm
    rw [h]; exact le_maximalIdeal hQp.ne_top
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (C.X.presheaf.stalk x) := by
    have := Ideal.height_strict_mono_of_is_prime hPm
    rw [hPh] at this
    have h4 : (2 : ℕ∞) ≤ (maximalIdeal (C.X.presheaf.stalk x)).height :=
      Order.add_one_le_of_lt this
    have h3 : ((2 : ℕ∞) : WithBot ℕ∞) ≤
        (((maximalIdeal (C.X.presheaf.stalk x)).height : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr h4
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h3
    exact h3
  have hx2 : ringKrullDim (C.X.presheaf.stalk x) = 2 := le_antisymm (hdim x) h2
  refine ⟨hx2, ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hz
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : C.X.Opens) from trivial)
  have hxV : x ∈ V := hxz.mem_open V.2 hzV
  let V' : C.X.affineOpens := ⟨V, hV⟩
  have hle := chart_prime_le_of_specializes V' hxV hzV hxz
  by_contra hzx
  have hlt : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal < (hV.primeIdealOf ⟨z, hzV⟩).asIdeal := by
    refine lt_of_le_of_ne hle fun h => hzx ?_
    have h3 := congrArg hV.fromSpec (PrimeSpectrum.ext h)
    rw [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at h3
    exact h3.symm
  have hhx := stalk_dim_eq_height hV ⟨x, hxV⟩
  have hhz := stalk_dim_eq_height hV ⟨z, hzV⟩
  rw [hx2] at hhx
  have hxh : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.height = 2 :=
    (WithBot.coe_inj (a := _) (b := (2 : ℕ∞))).mp hhx.symm
  have hzh : (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.height ≤ 2 := by
    have := hdim z
    rw [hhz] at this
    exact (WithBot.coe_le_coe (a := _) (b := (2 : ℕ∞))).mp this
  haveI : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.FiniteHeight :=
    ⟨Or.inr (by rw [hxh]; decide)⟩
  have := Ideal.height_strict_mono_of_is_prime hlt
  rw [hxh] at this
  exact absurd (lt_of_lt_of_le this hzh) (lt_irrefl _)

/-- The image `π_x ∈ 𝒪_{X,x}` of `ϖ ∈ 𝓞_K`. -/
def nodePi (x : C.X) (ϖ : 𝓞 K) : C.X.presheaf.stalk x :=
  (C.f.stalkMap x).hom ((Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ (C.f x) trivial
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ))

/-- `π_x ≠ 0` for `ϖ ≠ 0` (flatness: `𝒪_{X,x}` is torsion free over `𝒪_{Spec 𝓞_K, f x}`). -/
theorem nodePi_ne_zero (x : C.X) (ϖ : 𝓞 K) (hϖ : ϖ ≠ 0) : nodePi C x ϖ ≠ 0 := by
  haveI := C.flat
  set g := (Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ (C.f x) trivial
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ) with hg
  have hg0 : g ≠ 0 := by
    intro h
    apply hϖ
    have h1 := germ_injective_of_isIntegral (Spec (CommRingCat.of (𝓞 K))) (C.f x)
      (show C.f x ∈ (⊤ : (Spec (CommRingCat.of (𝓞 K))).Opens) from trivial)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ = 0 :=
      h1 (by rw [map_zero]; exact h)
    have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom h2
    simpa using h3
  letI : Algebra ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f x))
      (C.X.presheaf.stalk x) := (C.f.stalkMap x).hom.toAlgebra
  haveI : Module.Flat ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f x))
      (C.X.presheaf.stalk x) := Flat.stalkMap C.f x
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C.X.presheaf.stalk x)
    (mem_nonZeroDivisors_of_ne_zero hg0)
  intro h
  have h1 : g • (1 : C.X.presheaf.stalk x) = g • (0 : C.X.presheaf.stalk x) := by
    rw [smul_zero, Algebra.smul_def, mul_one]; exact h
  exact one_ne_zero (hreg h1)

/-- `π_x ∈ I_p` when `p ⤳ x` lies over `v ∋ ϖ`. -/
theorem nodePi_mem (U : C.X.affineOpens) (x : C.X) (hx : x ∈ U.1) (p : C.X) (hpx : p ⤳ x)
    (ϖ : 𝓞 K) (hϖ : ϖ ∈ (C.f p).asIdeal) : nodePi C x ϖ ∈ closureIdealAt U x hx p := by
  have hpU : p ∈ U.1 := hpx.mem_open U.1.2 hx
  letI := C.X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI := C.X.presheaf.algebra_section_stalk ⟨p, hpU⟩
  haveI := U.2.isLocalization_stalk ⟨p, hpU⟩
  set a : Γ(C.X, U.1) := (C.f.appLE ⊤ U.1 le_top).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ) with ha
  have hgerm : ∀ (y : C.X) (hy : y ∈ U.1), (C.X.presheaf.germ U.1 y hy).hom a =
      (C.f.stalkMap y).hom ((Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ (C.f y) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ)) := by
    intro y hy
    rw [Scheme.Hom.germ_stalkMap_apply, ha, Scheme.Hom.appLE, CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
  have hmem : a ∈ (U.2.primeIdealOf ⟨p, hpU⟩).asIdeal := by
    by_contra hna
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (C.X.presheaf.stalk p)
      (U.2.primeIdealOf ⟨p, hpU⟩).asIdeal a).mpr hna
    change IsUnit ((C.X.presheaf.germ U.1 p hpU).hom a) at hu
    rw [hgerm p hpU, isUnit_map_iff, ← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine'] at hu
    change (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ) ∉ (C.f p).asIdeal at hu
    exact hu (by simpa using hϖ)
  have he : closureIdealAt U x hx p = (U.2.primeIdealOf ⟨p, hpU⟩).asIdeal.map
      (algebraMap Γ(C.X, U.1) (C.X.presheaf.stalk x)) := by
    rw [closureIdealAt, vanishingIdeal_closure_ideal U p hpU]
    rfl
  rw [he, nodePi, ← hgerm x hx]
  exact Ideal.mem_map_of_mem _ hmem

/-- A surjective local map of local rings induces a bijection on residue fields; in particular
the residue cardinalities agree. -/
theorem natCard_residue_eq_of_surjective {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : Function.Surjective φ) :
    Nat.card (B ⧸ maximalIdeal B) = Nat.card (A ⧸ maximalIdeal A) := by
  have hle : maximalIdeal A ≤ (maximalIdeal B).comap φ := fun a ha =>
    map_nonunit φ a ha
  let ψ := Ideal.quotientMap (maximalIdeal B) φ hle
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hbij : Function.Bijective ψ :=
    ⟨ψ.injective, Ideal.quotientMap_surjective hφ⟩
  exact (Nat.card_congr (Equiv.ofBijective ψ hbij)).symm

/-- **Residue cardinality is a power of `q_v`.** `x` over `v`, `κ(x)` finite: `#κ(x) = q_v^d`,
`d ≥ 1`, `q_v ≥ 2`. -/
theorem residue_card_eq_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : C.X)
    (hxv : (C.f x).asIdeal = v.asIdeal)
    (hfin : Finite (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x))) :
    1 < Nat.card (𝓞 K ⧸ v.asIdeal) ∧ ∃ d : ℕ, 1 ≤ d ∧
      Nat.card (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)) =
        Nat.card (𝓞 K ⧸ v.asIdeal) ^ d := by
  haveI := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  letI : Field (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)) :=
    Ideal.Quotient.field _
  let ψ : 𝓞 K →+* (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)) :=
    (Ideal.Quotient.mk _).comp ((C.f.stalkMap x).hom.comp
      (((Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ (C.f x) trivial).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom))
  have hv : ∀ r ∈ v.asIdeal, ψ r = 0 := by
    intro r hr
    change Ideal.Quotient.mk _ (nodePi C x r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, nodePi, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_map_iff, ← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine']
    change ¬ ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv r) ∉ (C.f x).asIdeal)
    rw [not_not, hxv]
    simpa using hr
  let ψb := Ideal.Quotient.lift v.asIdeal ψ hv
  letI : Algebra (𝓞 K ⧸ v.asIdeal) (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)) :=
    ψb.toAlgebra
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Finite.of_injective ψb ψb.injective
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  letI := Fintype.ofFinite (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x))
  haveI : Module.Finite (𝓞 K ⧸ v.asIdeal)
      (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)) :=
    Module.Finite.of_finite
  refine ⟨Finite.one_lt_card, Module.finrank (𝓞 K ⧸ v.asIdeal)
    (C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x)), Module.finrank_pos, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := 𝓞 K ⧸ v.asIdeal)
    (V := C.X.presheaf.stalk x ⧸ maximalIdeal (C.X.presheaf.stalk x))

end ArithCoh.Deligne.Noether
