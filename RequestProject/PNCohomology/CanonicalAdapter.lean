module

public import RequestProject.PNTwist.LocalizedDegree
public import RequestProject.ProjectiveTwists.PNTwistFurtherRestriction
public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.Round4E.ProjectiveCurve

/-!
# Aristotle cohomology API on the canonical projective twisting sheaf

Compatibility names for the archived F2 proof chain. There is only one projective
space, twisting sheaf, coordinate frame, and scalar action: the existing canonical
objects. The archived homogeneous-fraction presentation is related to the canonical
section presentation by equality of values in the actual localization.

The generic fraction API and generic `secToLoc` proofs originate in supplied
Aristotle archive (9); canonical section transport and its comparison are integrated
here. No cohomology or finiteness claim is assumed by this adapter.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization
  ArithCoh.Geom ArithCoh.PN ArithCoh.ProjectiveTwists

namespace ArithCoh.PN

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- `Γ(D₊(f), 𝒪) ≃+* (A_f)_0` (Mathlib's `Proj.basicOpenIsoAway`). -/
def secAwayG {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) ≃+* Away 𝒜 f :=
  (Proj.basicOpenIsoAway 𝒜 f hf hm).symm.commRingCatIsoToRingEquiv

lemma secAwayG_symm_apply {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (a : Away 𝒜 f) :
    (secAwayG 𝒜 hf hm).symm a = (Proj.awayToSection 𝒜 f).hom a := rfl

lemma secAwayG_awayToSection {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (a : Away 𝒜 f) :
    secAwayG 𝒜 hf hm ((Proj.awayToSection 𝒜 f).hom a) = a := by
  rw [← secAwayG_symm_apply 𝒜 hf hm, RingEquiv.apply_symm_apply]

variable {𝒜}

/-- Restriction of `awayToSection` along `D₊(fg) ⊆ D₊(f)` is `awayToSection ∘ awayMap`. -/
lemma awayToSection_resO {f g x : A} {e : ℕ} (hg : g ∈ 𝒜 e) (hx : x = f * g) (a : Away 𝒜 f)
    (h : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f) :
    resO h ((Proj.awayToSection 𝒜 f).hom a) =
      (Proj.awayToSection 𝒜 x).hom (awayMap 𝒜 hg hx a) := by
  have := congrArg (fun φ => φ.hom a) (Proj.awayMap_awayToSection 𝒜 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at this
  rw [this]
  rfl

/-- The injective ring map `Γ(D₊(f), 𝒪) → A_f`, `s ↦ (s as a degree-0 fraction)`. -/
def secToLoc {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) →+* Localization.Away f :=
  (algebraMap (Away 𝒜 f) (Localization.Away f)).comp (secAwayG 𝒜 hf hm).toRingHom

lemma secToLoc_apply {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f)) : secToLoc hf hm s = (secAwayG 𝒜 hf hm s).val := rfl

lemma secToLoc_injective {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Function.Injective (secToLoc hf hm) :=
  (val_injective _).comp (secAwayG 𝒜 hf hm).injective

lemma secToLoc_awayToSection {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (a : Away 𝒜 f) :
    secToLoc hf hm ((Proj.awayToSection 𝒜 f).hom a) = a.val := by
  rw [secToLoc_apply, secAwayG_awayToSection]

/-- `secToLoc` does not depend on the chosen degree witness. -/
lemma secToLoc_congr {f : A} {m m' : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (hf' : f ∈ 𝒜 m')
    (hm' : 0 < m') (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f)) :
    secToLoc hf hm s = secToLoc hf' hm' s := by
  obtain ⟨a, rfl⟩ := (secAwayG 𝒜 hf hm).symm.surjective s
  rw [secAwayG_symm_apply, secToLoc_awayToSection, secToLoc_awayToSection]

/-- **Restriction maps of `𝒪_{Proj}` between basic opens are localisation maps**: for
`x = f g`, `D₊(x) ⊆ D₊(f)` and `s ∈ Γ(D₊(f), 𝒪)`, `secToLoc (s|_{D₊(x)}) = locMap (secToLoc s)`. -/
theorem secToLoc_resO {f g x : A} {m e : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (h : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f)
    (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f)) :
    secToLoc (mul_mem_x hf hg hx) (by omega) (resO h s) = locMap ⟨g, hx⟩ (secToLoc hf hm s) := by
  obtain ⟨a, rfl⟩ := (secAwayG 𝒜 hf hm).symm.surjective s
  rw [secAwayG_symm_apply, awayToSection_resO hg hx, secToLoc_awayToSection,
    secToLoc_awayToSection, val_awayMap_eq_locMap]

end ArithCoh.PN

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

abbrev Xn {R : Type} [CommRing R] {N : ℕ} (i : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) R := MvPolynomial.X i
abbrev stdOpen (i : Fin (N + 1)) : (space R N).Opens := standardOpen R N i
lemma iSup_stdOpen : (⨆ i, stdOpen R N i) = ⊤ := standardOpen_covers R N

variable {R N}

lemma Xn_mem (i : Fin (N + 1)) : Xn (R := R) (N := N) i ∈ grading R N 1 :=
  coordinate_mem R N i

abbrev twistCoord (n : ℤ) (i : Fin (N + 1)) {W : (space R N).Opens}
    (hW : W ≤ stdOpen R N i) : Γ(PNTwist R N n, W) ≃ₗ[Γ(space R N, W)] Γ(space R N, W) :=
  twistChartSections R N n i hW

abbrev twistRes (n : ℤ) {W W' : (space R N).Opens} (h : W' ≤ W) :
    Γ(PNTwist R N n, W) →+ Γ(PNTwist R N n, W') :=
  ((PNTwist R N n).presheaf.map (homOfLE h).op).hom

lemma twistCoord_res (n : ℤ) (i : Fin (N + 1)) {W W' : (space R N).Opens}
    (hW : W ≤ stdOpen R N i) (h : W' ≤ W) (s : Γ(PNTwist R N n, W)) :
    twistCoord n i (h.trans hW) (twistRes n h s) = resO h (twistCoord n i hW s) :=
  twistChartSections_res R N n i hW h s

abbrev P1Comparison (R : Type) [CommRing R] (n : ℤ) := PNTwist_p1_iso R n

/-- This is the existing canonical action, not a new instance. -/
lemma away_smul_def (n : ℤ) (f : MvPolynomial (Fin (N + 1)) R)
    (z : Away (grading R N) f) (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    z • s = (Proj.awayToSection (grading R N) f).hom z • s := rfl

section SectionEquiv

variable (n : ℤ) (i : Fin (N + 1)) {f : MvPolynomial (Fin (N + 1)) R} {d : ℕ}
  (hf : f ∈ grading R N d) (hd : 0 < d) {g : MvPolynomial (Fin (N + 1)) R}
  (hg : g ∈ grading R N (d - 1)) (hfg : f = Xn i * g)

include hfg in
lemma basicOpen_le_std : Proj.basicOpen (grading R N) f ≤ stdOpen R N i :=
  productBasicOpen_le R N i hfg

abbrev frameN : (Localization.Away f)ˣ := frameUnit hfg ^ n

/-- Canonical sections in Aristotle's homogeneous-fraction presentation. -/
def sectionEquiv :
    Γ(PNTwist R N n, Proj.basicOpen (grading R N) f) ≃ₗ[Away (grading R N) f] AwayDeg hf hd n :=
  (twistSectionToAway R N n i f hf hd (basicOpen_le_std i hfg)).trans
    (awayDegFrameEquiv hf hd (Xn_mem i) hg hfg n)

lemma sectionEquiv_val (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    (sectionEquiv n i hf hd hg hfg s : Localization.Away f) =
      secToLoc hf hd (twistCoord n i (basicOpen_le_std i hfg) s) *
        ((frameN n i hfg : (Localization.Away f)ˣ) : Localization.Away f) := rfl

/-- The two genuine coordinate units have identical underlying localization values. -/
lemma frameN_eq_coordinatePower : frameN n i hfg = coordinatePowerAtProduct hfg n := by
  have hu : frameUnit hfg =
      Units.map (awayLocalizationMap (show Xn (R := R) i ∣ f from ⟨g, hfg⟩)).toMonoidHom
        (coordinateUnit (Xn (R := R) i)) := by
    apply Units.ext
    change algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away f) (Xn i) =
      awayLocalizationMap (show Xn (R := R) i ∣ f from ⟨g, hfg⟩)
        (algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (Xn i)) (Xn i))
    rw [awayLocalizationMap_algebraMap]
  rw [frameN, coordinatePowerAtProduct, map_zpow, hu]

/-- The archived and canonical section formulas give the very same fraction. -/
lemma sectionEquiv_val_eq_canonical (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    (sectionEquiv n i hf hd hg hfg s : Localization.Away f) =
      (PNTwist_productSections R N n i hg hfg s : Localization.Away f) := by
  rw [sectionEquiv_val, frameN_eq_coordinatePower]
  change (basicSectionRingEquiv R N f hf hd
    (twistChartSections R N n i (basicOpen_le_std i hfg) s)).val *
      (coordinatePowerAtProduct hfg n : Localization.Away f) =
    (coordinatePowerAtProduct hfg n : Localization.Away f) *
      (basicSectionRingEquiv R N f _ _ (twistChartSections R N n i _ s)).val
  rw [basicSectionRingEquiv_degree_independent R N f hf hd
    (hfg ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)]
  exact mul_comm _ _

lemma sectionEquiv_indep (j : Fin (N + 1)) {g' : MvPolynomial (Fin (N + 1)) R}
    (hg' : g' ∈ grading R N (d - 1)) (hfg' : f = Xn j * g')
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    sectionEquiv n i hf hd hg hfg s = sectionEquiv n j hf hd hg' hfg' s := by
  apply Subtype.ext
  rw [sectionEquiv_val_eq_canonical, sectionEquiv_val_eq_canonical]
  exact congrArg Subtype.val (PNTwist_productSections_independent R N n i j hg hg' hfg hfg' s)

/-- Actual restrictions agree with the actual localization maps. -/
theorem sectionEquiv_res_val {e : ℕ} {h f' : MvPolynomial (Fin (N + 1)) R}
    (hh : h ∈ grading R N e) (hf' : f' = f * h) (j : Fin (N + 1))
    {g₂ : MvPolynomial (Fin (N + 1)) R} (hg₂ : g₂ ∈ grading R N (d + e - 1))
    (hfg₂ : f' = Xn j * g₂) (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    (sectionEquiv n j (mul_mem_x hf hh hf') (by omega) hg₂ hfg₂
        (twistRes n (Proj.basicOpen_mono _ _ _ ⟨h, hf'⟩) s) : Localization.Away f') =
      locMap ⟨h, hf'⟩ (sectionEquiv n i hf hd hg hfg s : Localization.Away f) := by
  rw [sectionEquiv_val_eq_canonical, sectionEquiv_val_eq_canonical]
  have hind := PNTwist_productSections_independent R N n j i hg₂
    (SetLike.mul_mem_graded hg hh) hfg₂ (show f' = Xn i * (g * h) by rw [hf', hfg, mul_assoc])
    (twistRes n (Proj.basicOpen_mono _ _ _ ⟨h, hf'⟩) s)
  rw [congrArg Subtype.val hind]
  exact congrArg Subtype.val (PNTwist_productSections_restrict R N n i hg hh hfg hf' s)

end SectionEquiv
end ArithCoh.Projective
