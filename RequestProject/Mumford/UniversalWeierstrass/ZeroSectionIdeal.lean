import RequestProject.Mumford.UniversalWeierstrass.SchemeModel
import RequestProject.Mumford.UniversalWeierstrass.ZeroSection
import RequestProject.Infrastructure.TwoChartQS
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# `curve W` is quasi-separated; the zero section as a Mathlib ideal sheaf

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §25 and the committed receipt.

* `quasiSeparatedSpace_curve`: the glued curve is quasi-separated. Its two affine charts `D₊Z`,
  `D₊Y` meet in the affine overlap (`Infrastructure/TwoChartQS.lean`).
* `σO W : Spec k ⟶ curve W`, the zero section `Spec k → D₊Y → E_W`. It is quasi-compact
  (`Spec k` is quasi-compact and `curve W` quasi-separated), so its kernel
  `(σO W).ker : (curve W).IdealSheafData` is computed chart by chart by `Scheme.Hom.ker_apply`:
  - `zeroSection_ker_UZ`: on `D₊Z` it is `⊤`, because `O ∉ D₊Z` (`zeroSection_preimage_UZ`);
  - `zeroSection_ker_UY`: on `D₊Y`, under `Γ(E_W, D₊Y) ≅ Γ(Spec O(D₊Y), ⊤) ≅ O(D₊Y)`, it is the
    ideal `I_O = ker(σ_O : O(D₊Y) → k)` used throughout (`IO`).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

noncomputable section

namespace ArithCoh.UniversalWeierstrass

variable {k : Type u} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

lemma isAffineOpen_UZ' : IsAffineOpen (UZ W) :=
  (isAffineOpen_top (Spec (CommRingCat.of (ZRing W)))).image_of_isOpenImmersion (ιZ W)

lemma isAffineOpen_UY' : IsAffineOpen (UY W) :=
  (isAffineOpen_top (Spec (CommRingCat.of (YRing W)))).image_of_isOpenImmersion (ιY W)

lemma isAffineOpen_UO : IsAffineOpen (UO W) :=
  (isAffineOpen_top (Spec (CommRingCat.of (OvRing W)))).image_of_isOpenImmersion (ιOv W)

/-- **The projective Weierstrass curve is quasi-separated.** -/
instance quasiSeparatedSpace_curve : QuasiSeparatedSpace (curve W) :=
  ArithCoh.Infrastructure.quasiSeparatedSpace_of_two_affine (UZ W) (UY W) (isAffineOpen_UZ' W)
    (isAffineOpen_UY' W) (UZ_sup_UY W) (by rw [UZ_inf_UY]; exact isAffineOpen_UO W)

/-- The zero section on the chart at infinity, `Spec k → D₊Y`, from `σ_O : O(D₊Y) → k`. -/
abbrev σOY : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (YRing W)) :=
  Spec.map (CommRingCat.ofHom (zeroSectionHom W).toRingHom)

/-- **The zero section** `σ_O : Spec k → E_W`. -/
abbrev σO : Spec (CommRingCat.of k) ⟶ curve W := σOY W ≫ ιY W

instance : QuasiCompact (σO W) := quasiCompact_of_compactSpace _

/-- Its support is the closure of the image of `σ_O` (Mathlib's `Scheme.Hom.support_ker`). -/
theorem zeroSection_ker_support : ((σO W).ker.support : Set (curve W)) = closure (Set.range (σO W)) :=
  Scheme.Hom.support_ker _

/-- `O ∉ D₊Z`: the zero section misses the affine chart. -/
theorem zeroSection_preimage_UZ : σO W ⁻¹ᵁ UZ W = ⊥ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hY : (σO W) x ∈ UY W := ⟨σOY W x, trivial, rfl⟩
  have hO : (σO W) x ∈ UO W := by rw [← UZ_inf_UY]; exact ⟨hx, hY⟩
  obtain ⟨c, -, hc⟩ := hO
  rw [ιOv_eq] at hc
  have hinj := (ιY W).isOpenEmbedding.injective
  have hp : Spec.map (φY W) c = σOY W x := hinj (by rw [← Scheme.Hom.comp_apply]; exact hc)
  have hz : bz W ∈ (σOY W x).asIdeal := by
    show zeroSectionHom W (bz W) ∈ x.asIdeal
    rw [show bz W = zY W from rfl, zeroSectionHom_zY]
    exact zero_mem _
  rw [← hp] at hz
  have hz' : resY W (bz W) ∈ c.asIdeal := hz
  exact c.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz' (resY_bz_unit W))

/-- **On `D₊Z` the ideal sheaf of `O` is the unit ideal.** -/
theorem zeroSection_ker_UZ : (σO W).ker.ideal ⟨UZ W, isAffineOpen_UZ' W⟩ = ⊤ := by
  rw [Scheme.Hom.ker_apply]
  haveI : Subsingleton Γ(Spec (CommRingCat.of k), σO W ⁻¹ᵁ UZ W) := by
    rw [zeroSection_preimage_UZ]; infer_instance
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker]
  exact Subsingleton.elim _ _

/-- **On `D₊Y` the ideal sheaf of `O` is `I_O`**, under
`Γ(E_W, D₊Y) ≅ Γ(Spec O(D₊Y), ⊤) ≅ O(D₊Y)`. -/
theorem zeroSection_ker_UY :
    (((σO W).ker.ideal ⟨UY W, isAffineOpen_UY' W⟩).comap ((ιY W).appIso ⊤).inv.hom).comap
        (Scheme.ΓSpecIso (CommRingCat.of (YRing W))).inv.hom = IO W := by
  have H : IsPullback (σOY W) (𝟙 _) (ιY W) (σO W) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (σO W) (σOY W) (𝟙 _) (ιY W) H
    ⟨⊤, isAffineOpen_top _⟩
  rw [← h, Scheme.Hom.ker_apply]
  ext a
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (zeroSectionHom W).toRingHom)
  have e : (σOY W).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (YRing W))).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (zeroSectionHom W a) := by
    apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
    have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of (YRing W))).inv.hom a)) hn
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    refine this.trans ?_
    simp [Iso.commRingCatIsoToRingEquiv]
  rw [e]
  constructor
  · intro h0
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom h0
    simpa using this
  · intro h0
    show _ = 0
    rw [show zeroSectionHom W a = 0 from h0, map_zero]

end ArithCoh.UniversalWeierstrass
