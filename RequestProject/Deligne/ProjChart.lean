import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import RequestProject.Deligne.SchemeP1Chart
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# A06 M13: the `ℙ¹`-chart of two linear forms on `Proj`

`𝒜` an `ℕ`-graded `R`-algebra, `f, g ∈ 𝒜 1`.
* `ratio`: the section `g/f` on `D₊(f)`; `basicOpen_ratio`: `D(g/f) = D₊(f) ⊓ D₊(g)`;
* `res_ratio`, `awayMap_mul_eq_one`, `ratio_mul_ratio`: `(g/f)·(f/g) = 1` on `D₊(f) ⊓ D₊(g)`;
* `isLocalizationElem_sum`, `isLocalizationElem_self`: `ℓ ↦ ℓ/f` is `ℤ`-linear, `f/f = 1`;
* `chartOfForms`: for `G : X → Proj 𝒜` affine with `G⁻¹D₊(f) ⊔ G⁻¹D₊(g) = ⊤`, a `SchemeP1Chart`
  with `U = G⁻¹D₊(f)`, `V = G⁻¹D₊(g)`, `x = G^*(g/f)`, `y = G^*(f/g)`.
-/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization ArithCoh.Geom
universe u
namespace ArithCoh.Deligne.A06.PC

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {f ℓ : A} (hf : f ∈ 𝒜 1) (hℓ : ℓ ∈ 𝒜 1)

/-- The section `ℓ / f` of `𝒪` on `D₊(f)`. -/
def ratio : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) :=
  Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hℓ)

lemma fromSpec_eq : (Proj.isAffineOpen_basicOpen 𝒜 f hf one_pos).fromSpec =
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf one_pos := by
  rw [IsAffineOpen.fromSpec, Proj.awayι, ← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec,
    IsAffineOpen.isoSpec_inv_toSpecΓ_assoc]

/-- **`D(ℓ/f) = D₊(f) ⊓ D₊(ℓ)`** on `Proj`. -/
lemma basicOpen_ratio :
    (Proj 𝒜).basicOpen (ratio 𝒜 hf hℓ) = Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 ℓ := by
  set hO := Proj.isAffineOpen_basicOpen 𝒜 f hf one_pos
  have h1 : hO.fromSpec ⁻¹ᵁ (Proj 𝒜).basicOpen (ratio 𝒜 hf hℓ) =
      hO.fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 ℓ := by
    rw [hO.fromSpec_preimage_basicOpen, fromSpec_eq 𝒜 hf, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 hf one_pos hℓ one_pos, SpecMap_preimage_basicOpen]
    rfl
  have h2 := congrArg (hO.fromSpec ''ᵁ ·) h1
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, hO.opensRange_fromSpec] at h2
  rw [← h2, inf_eq_right.mpr (Scheme.basicOpen_le _ _)]

variable {g : A} (hg : g ∈ 𝒜 1)

/-- Restriction of `ℓ/f` to `D₊(f g)` is `awayMap (ℓ/f)`. -/
lemma res_ratio {x : A} (hx : x = f * g) :
    (Proj 𝒜).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨g, hx⟩)).op (ratio 𝒜 hf hℓ) =
      Proj.awayToSection 𝒜 x (awayMap 𝒜 hg hx (Away.isLocalizationElem hf hℓ)) := by
  rw [ratio, ← CommRingCat.comp_apply, ← Proj.awayMap_awayToSection 𝒜 hg hx]
  rfl

/-- `(g/f) · (f/g) = 1` in `A_{(fg)}`. -/
lemma awayMap_mul_eq_one :
    awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hg) *
      awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hf) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  simp only [Away.isLocalizationElem, Away.mk, val_awayMap_mk]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩

lemma val_sum {x : A} {n : ℕ} (c : Fin n → ℤ) (t : Fin n → HomogeneousLocalization.Away 𝒜 x) :
    (∑ j, c j • t j).val = ∑ j, c j • (t j).val := by
  classical
  have : ∀ s : Finset (Fin n), (∑ j ∈ s, c j • t j).val = ∑ j ∈ s, c j • (t j).val := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add,
        HomogeneousLocalization.val_zsmul, ih]
  exact this Finset.univ

/-- `ℓ ↦ ℓ/f` is `ℤ`-linear. -/
lemma isLocalizationElem_sum {n : ℕ} (c : Fin n → ℤ) (g : Fin n → A) (hg : ∀ j, g j ∈ 𝒜 1)
    (hs : ∑ j, c j • g j ∈ 𝒜 1) :
    Away.isLocalizationElem hf hs = ∑ j, c j • Away.isLocalizationElem hf (hg j) := by
  apply HomogeneousLocalization.val_injective
  rw [val_sum]
  simp only [Away.isLocalizationElem, Away.val_mk, pow_one]
  have key : ∀ (x : A) (b : Submonoid.powers f), Localization.mk x b =
      algebraMap A (Localization.Away f) x * Localization.mk 1 b := by
    intro x b; rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  rw [key, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key (g j), map_zsmul, smul_mul_assoc]

lemma isLocalizationElem_self : Away.isLocalizationElem hf hf = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [Away.isLocalizationElem, Away.val_mk, HomogeneousLocalization.val_one, pow_one]
  exact Localization.mk_self ⟨f, _⟩

open ArithCoh.Geom in
/-- **`(g/f)|·(f/g)| = 1` on `D₊(f) ⊓ D₊(g)`.** -/
lemma ratio_mul_ratio :
    resO (X := Proj 𝒜) inf_le_left (ratio 𝒜 hf hg) * resO (X := Proj 𝒜) inf_le_right (ratio 𝒜 hg hf) = 1 := by
  have hW : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 (f * g) :=
    (Proj.basicOpen_mul 𝒜 f g).ge
  have e1 := res_ratio 𝒜 hf hg hg (rfl : f * g = f * g)
  have e2 := res_ratio 𝒜 hg hf hf (mul_comm f g)
  rw [← resO_resO (Proj.basicOpen_mono 𝒜 _ _ ⟨g, rfl⟩) hW,
    ← resO_resO (Proj.basicOpen_mono 𝒜 _ _ ⟨f, mul_comm f g⟩) hW, ← map_mul]
  change resO hW ((Proj 𝒜).presheaf.map _ (ratio 𝒜 hf hg) * (Proj 𝒜).presheaf.map _ (ratio 𝒜 hg hf)) = 1
  rw [e1, e2, ← map_mul, awayMap_mul_eq_one, map_one, map_one]

section chart
variable {X : Scheme.{u}} {k : Type u} [Field k] (φ : k →+* Γ(X, ⊤)) (G : X ⟶ Proj 𝒜) [IsAffineHom G]

omit [IsAffineHom G] in
lemma app_resO {O O' : (Proj 𝒜).Opens} (h : O' ≤ O) (t : Γ(Proj 𝒜, O)) :
    resO (G.preimage_mono h) (G.app O t) = G.app O' (resO h t) := by
  have := congr($(G.naturality (homOfLE h).op) t)
  exact this.symm

/-- **The `ℙ¹`-chart of two linear forms** `f, g` with `G⁻¹D₊(f) ⊔ G⁻¹D₊(g) = ⊤`:
`U = G⁻¹D₊(f)`, `V = G⁻¹D₊(g)`, `x = g/f`, `y = f/g`. -/
def chartOfForms (hsup : G ⁻¹ᵁ Proj.basicOpen 𝒜 f ⊔ G ⁻¹ᵁ Proj.basicOpen 𝒜 g = ⊤) :
    SchemeP1Chart φ where
  U := G ⁻¹ᵁ Proj.basicOpen 𝒜 f
  V := G ⁻¹ᵁ Proj.basicOpen 𝒜 g
  affU := (Proj.isAffineOpen_basicOpen 𝒜 f hf one_pos).preimage G
  affV := (Proj.isAffineOpen_basicOpen 𝒜 g hg one_pos).preimage G
  sup := hsup
  x := G.app _ (ratio 𝒜 hf hg)
  y := G.app _ (ratio 𝒜 hg hf)
  infx := by rw [← Scheme.preimage_basicOpen, basicOpen_ratio]; rfl
  infy := by rw [← Scheme.preimage_basicOpen, basicOpen_ratio, inf_comm]; rfl
  xy := by
    change resO (G.preimage_mono (inf_le_left : Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ _))
      (G.app _ (ratio 𝒜 hf hg)) * resO (G.preimage_mono (inf_le_right :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ _)) (G.app _ (ratio 𝒜 hg hf)) = 1
    rw [app_resO 𝒜 G inf_le_left, app_resO 𝒜 G inf_le_right, ← map_mul, ratio_mul_ratio, map_one]

end chart
end ArithCoh.Deligne.A06.PC
