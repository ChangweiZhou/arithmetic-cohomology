module

public import RequestProject.SerreLambda.QuotientExtScalars

/-!
# Actual Ext in source and coefficient frames

The coordinate equivalence is the existing linear precomposition and
postcomposition on modern Ext. Source-coordinate changes act inversely;
coefficient-coordinate changes act directly. The quotient scalar action is
the already descended ambient action from `QuotientExtScalars`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

universe u

variable {B : Type u} [CommRing B] (I : Ideal B)

/-- Actual multiplication by a quotient scalar, as a morphism of B-modules. -/
def quotientScalarHom (a : B ⧸ I) :
    ModuleCat.of B (B ⧸ I) ⟶ ModuleCat.of B (B ⧸ I) :=
  ModuleCat.ofHom
    { toFun := fun x => a * x
      map_add' := mul_add a
      map_smul' := fun r x => by
        change a * (Ideal.Quotient.mk I r * x) = Ideal.Quotient.mk I r * (a * x)
        exact mul_left_comm _ _ _ }

@[simp] theorem quotientScalarHom_apply (a x : B ⧸ I) :
    quotientScalarHom I a x = a * x := rfl

@[simp] theorem quotientScalarHom_one :
    quotientScalarHom I 1 = 𝟙 (ModuleCat.of B (B ⧸ I)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact one_mul x

@[simp] theorem quotientScalarHom_comp (a b : B ⧸ I) :
    quotientScalarHom I a ≫ quotientScalarHom I b =
      quotientScalarHom I (a * b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b * (a * x) = (a * b) * x
  rw [← mul_assoc, mul_comm b a]

/-- This quotient multiplication map is the original ambient scalar map
whenever its scalar is represented by an element of B. -/
@[simp] theorem quotientScalarHom_mk (r : B) :
    quotientScalarHom I (Ideal.Quotient.mk I r) =
      r • 𝟙 (ModuleCat.of B (B ⧸ I)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Invertibility is required only for the source-coordinate change that
must be inverted. Both arrows are actual multiplication maps. -/
def quotientScalarIso (a : (B ⧸ I)ˣ) :
    ModuleCat.of B (B ⧸ I) ≅ ModuleCat.of B (B ⧸ I) where
  hom := quotientScalarHom I (a : B ⧸ I)
  inv := quotientScalarHom I ((a⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp] theorem quotientScalarIso_hom (a : (B ⧸ I)ˣ) :
    (quotientScalarIso I a).hom = quotientScalarHom I (a : B ⧸ I) := rfl

@[simp] theorem quotientScalarIso_inv (a : (B ⧸ I)ˣ) :
    (quotientScalarIso I a).inv =
      quotientScalarHom I ((a⁻¹ : (B ⧸ I)ˣ) : B ⧸ I) := rfl

/-- The genuine quotient action agrees with precomposition by the actual
quotient multiplication map. The proof descends the ambient scalar identity
using quotient surjectivity; it does not transfer an action through a frame. -/
theorem quotientExt_precomp_quotientScalarHom (T : ModuleCat.{u} B) (q : ℕ)
    (a : B ⧸ I) (x : Ext (ModuleCat.of B (B ⧸ I)) T q) :
    letI := quotientExtModule I T q
    (Ext.mk₀ (quotientScalarHom I a)).comp x (zero_add q) = a • x := by
  letI := quotientExtModule I T q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientScalarHom_mk, Ext.mk₀_smul, Ext.smul_comp,
    Ext.mk₀_id_comp, quotientExt_mk_smul]

/-- Postcomposition by the actual coefficient scalar map has its direct
quotient scalar, for the same descended action. -/
theorem quotientExt_postcomp_scalar (T : ModuleCat.{u} B) (q : ℕ)
    (r : B) (x : Ext (ModuleCat.of B (B ⧸ I)) T q) :
    letI := quotientExtModule I T q
    x.comp (Ext.mk₀ (r • 𝟙 T)) (add_zero q) = Ideal.Quotient.mk I r • x := by
  letI := quotientExtModule I T q
  rw [quotientExt_mk_smul, ← Ext.smul_eq_comp_mk₀]

section Frames

variable {M W : ModuleCat.{u} B}

/-- Coordinate transport of actual Ext through actual source and coefficient
frames, built from the existing B-linear Ext composition maps. -/
def framedExtEquiv (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eW : W ≅ ModuleCat.of B B) (q : ℕ) :
    Ext M W q ≃ₗ[B] Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) q where
  toLinearMap :=
    ((Ext.mk₀ eW.hom).postcompOfLinear B _ (add_zero q)).comp
      ((Ext.mk₀ eM.inv).precompOfLinear B W (zero_add q))
  invFun x := ((Ext.mk₀ eM.hom).comp x (zero_add q)).comp
    (Ext.mk₀ eW.inv) (add_zero q)
  left_inv x := by
    change ((Ext.mk₀ eM.hom).comp
      (((Ext.mk₀ eM.inv).comp x (zero_add q)).comp
        (Ext.mk₀ eW.hom) (add_zero q)) (zero_add q)).comp
      (Ext.mk₀ eW.inv) (add_zero q) = x
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
      Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  right_inv x := by
    change ((Ext.mk₀ eM.inv).comp
      (((Ext.mk₀ eM.hom).comp x (zero_add q)).comp
        (Ext.mk₀ eW.inv) (add_zero q)) (zero_add q)).comp
      (Ext.mk₀ eW.hom) (add_zero q) = x
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
      Ext.comp_mk₀_id, Ext.mk₀_id_comp]

/-- Exact representative formula: inverse source frame, then coefficient
frame, with their degree-zero Ext representatives. -/
@[simp] theorem framedExtEquiv_apply (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eW : W ≅ ModuleCat.of B B) (q : ℕ) (x : Ext M W q) :
    framedExtEquiv I eM eW q x =
      ((Ext.mk₀ eM.inv).comp x (zero_add q)).comp
        (Ext.mk₀ eW.hom) (add_zero q) := rfl

@[simp] theorem framedExtEquiv_symm_apply (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eW : W ≅ ModuleCat.of B B) (q : ℕ)
    (x : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) q) :
    (framedExtEquiv I eM eW q).symm x =
      ((Ext.mk₀ eM.hom).comp x (zero_add q)).comp
        (Ext.mk₀ eW.inv) (add_zero q) := rfl

/-- Same-ring naturality for literal source and coefficient morphism squares.
It does not assume the horizontal morphisms are scalar or invertible. -/
theorem framedExtEquiv_naturality {M' W' : ModuleCat.{u} B}
    (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eM' : M' ≅ ModuleCat.of B (B ⧸ I))
    (eW : W ≅ ModuleCat.of B B) (eW' : W' ≅ ModuleCat.of B B)
    (s : M' ⟶ M) (t : W ⟶ W')
    (s₀ : ModuleCat.of B (B ⧸ I) ⟶ ModuleCat.of B (B ⧸ I))
    (t₀ : ModuleCat.of B B ⟶ ModuleCat.of B B)
    (hs : s ≫ eM.hom = eM'.hom ≫ s₀)
    (ht : t ≫ eW'.hom = eW.hom ≫ t₀) (q : ℕ) (x : Ext M W q) :
    framedExtEquiv I eM' eW' q
        (((Ext.mk₀ s).comp x (zero_add q)).comp (Ext.mk₀ t) (add_zero q)) =
      ((Ext.mk₀ s₀).comp (framedExtEquiv I eM eW q x) (zero_add q)).comp
        (Ext.mk₀ t₀) (add_zero q) := by
  have hsi : eM'.inv ≫ s = s₀ ≫ eM.inv := by
    apply (cancel_mono eM.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using congrArg (fun f => eM'.inv ≫ f) hs
  simp only [framedExtEquiv_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc, hsi, ht]

/-- Exact frame-change factor on actual Ext. If the source coordinates
change by multiplication by u and coefficient coordinates by multiplication
by v, the Ext coordinates change by the quotient of v times u inverse. -/
theorem framedExtEquiv_frame_change
    (eM eM' : M ≅ ModuleCat.of B (B ⧸ I))
    (eW eW' : W ≅ ModuleCat.of B B) (u : (B ⧸ I)ˣ) (v : B)
    (hM : eM'.hom = eM.hom ≫ quotientScalarHom I (u : B ⧸ I))
    (hW : eW'.hom = eW.hom ≫ (v • 𝟙 (ModuleCat.of B B)))
    (q : ℕ) (x : Ext M W q) :
    letI := quotientExtModule I (ModuleCat.of B B) q
    framedExtEquiv I eM' eW' q x =
      (Ideal.Quotient.mk I v * ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)) •
        framedExtEquiv I eM eW q x := by
  letI := quotientExtModule I (ModuleCat.of B B) q
  have hs : (𝟙 M) ≫ eM.hom =
      eM'.hom ≫ quotientScalarHom I ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I) := by
    rw [hM, Category.assoc, quotientScalarHom_comp]
    simp
  have ht : (𝟙 W) ≫ eW'.hom = eW.hom ≫ (v • 𝟙 (ModuleCat.of B B)) := by
    simpa only [Category.id_comp] using hW
  have hn := framedExtEquiv_naturality I eM eM' eW eW' (𝟙 M) (𝟙 W)
    (quotientScalarHom I ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I))
    (v • 𝟙 (ModuleCat.of B B)) hs ht q x
  simpa only [Ext.mk₀_id_comp, Ext.comp_mk₀_id,
    quotientExt_precomp_quotientScalarHom, quotientExt_postcomp_scalar,
    smul_smul] using hn

end Frames

end ArithCoh.SerreLambda
