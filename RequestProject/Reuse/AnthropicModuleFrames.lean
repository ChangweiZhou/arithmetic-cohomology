module

/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected unit-section and Frame declarations from
Definitions/Def_AlgebraicGeometry_ModulesSectionsTensor.lean,
pin 6e837e75355538c7f80bab5b956861e86c4eacc2, blob b8bca2121579625bb6b374ca59c43785c51a8c7f.
Modified 2026-10-09: use SheafOfModules.unit directly, discard unrelated
tensor/tensor-power definitions, and add the rank-one affine-basis criterion.
Source-only; no compiler check. See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
public import RequestProject.Reuse.AnthropicAffineSectionBases
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

set_option autoImplicit false

universe u
open CategoryTheory Opposite AlgebraicGeometry
noncomputable section
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} {U : X.Opens}

variable (U) in
def unitSection : Γ(SheafOfModules.unit X.ringCatSheaf, U) := (1 : Γ(X, U))

lemma unitSection_def : (unitSection U : Γ(SheafOfModules.unit X.ringCatSheaf, U)) = (1 : Γ(X, U)) := rfl

@[simp] lemma map_unitSection {V : X.Opens} (i : V ⟶ U) :
    (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map i.op (unitSection U) = unitSection V :=
  (X.presheaf.map i.op).hom.map_one

lemma smul_unitSection (g : Γ(X, U)) : g • unitSection U = (g : Γ(X, U)) :=
  mul_one g

lemma smul_unitSection_bijective : Function.Bijective fun g : Γ(X, U) => g • unitSection U := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (x : Γ(X, U)), fun g => ?_, fun x => ?_⟩
  · exact mul_one g
  · exact mul_one (show Γ(X, U) from x)


section Frame

variable {M : X.Modules} {U : X.Opens}

def IsFrameOn (s : Γ(M, U)) (V : X.Opens) : Prop :=
  ∀ ⦃W : X.Opens⦄ (hWU : W ≤ U), W ≤ V →
    Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE hWU).op s : Γ(M, W))

namespace IsFrameOn

variable {s : Γ(M, U)} {V : X.Opens}

lemma bijective (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) :
    Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE hWU).op s : Γ(M, W)) :=
  h hWU hWV

lemma mono (h : IsFrameOn s V) {V' : X.Opens} (hV' : V' ≤ V) : IsFrameOn s V' :=
  fun _ hWU hWV' => h hWU (hWV'.trans hV')

lemma of_inf (h : IsFrameOn s (V ⊓ U)) : IsFrameOn s V :=
  fun _ hWU hWV => h hWU (le_inf hWV hWU)

lemma inf_iff : IsFrameOn s (V ⊓ U) ↔ IsFrameOn s V :=
  ⟨of_inf, fun h => h.mono inf_le_left⟩

lemma map (h : IsFrameOn s V) {U' : X.Opens} (i : U' ⟶ U) :
    IsFrameOn (M.presheaf.map i.op s) V := by
  intro W hWU' hWV
  have e : M.presheaf.map (homOfLE hWU').op (M.presheaf.map i.op s) =
      M.presheaf.map (homOfLE (hWU'.trans i.le)).op s := by
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  simp only [e]
  exact h (hWU'.trans i.le) hWV

lemma existsUnique (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (x : Γ(M, W)) :
    ∃! g : Γ(X, W), g • M.presheaf.map (homOfLE hWU).op s = x :=
  (Function.bijective_iff_existsUnique _).1 (h hWU hWV) x

lemma smul_eq_zero_iff (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W)) :
    g • M.presheaf.map (homOfLE hWU).op s = 0 ↔ g = 0 := by
  constructor
  · intro hg
    apply (h hWU hWV).1
    change g • M.presheaf.map (homOfLE hWU).op s = (0 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s
    rw [hg, zero_smul]
  · rintro rfl
    exact zero_smul _ _

end IsFrameOn

lemma isFrameOn_unitSection (V : X.Opens) : IsFrameOn (unitSection U) V := by
  intro W hWU _
  have e : (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map (homOfLE hWU).op (unitSection U) = unitSection W :=
    map_unitSection _
  simp only [e]
  exact smul_unitSection_bijective

lemma IsFrameOn.map_iso {N : X.Modules} {s : Γ(M, U)} {V : X.Opens} (h : IsFrameOn s V) (e : M ≅ N) :
    IsFrameOn (e.hom.app U s) V := by
  intro W hWU hWV
  have nat : N.presheaf.map (homOfLE hWU).op (e.hom.app U s) =
      e.hom.app W (M.presheaf.map (homOfLE hWU).op s) := by
    have := (e.hom.mapPresheaf).naturality (homOfLE hWU).op
    exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, W))) this) s).symm
  simp only [nat]
  have hb : Function.Bijective (e.hom.app W : Γ(M, W) → Γ(N, W)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨e.inv.app W, fun x => ?_, fun y => ?_⟩
    · change (e.hom.app W ≫ e.inv.app W) x = x
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
    · change (e.inv.app W ≫ e.hom.app W) y = y
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  have : (fun g : Γ(X, W) => g • e.hom.app W (M.presheaf.map (homOfLE hWU).op s)) =
      (e.hom.app W) ∘ fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s := by
    funext g
    simp only [Function.comp_apply, Scheme.Modules.Hom.app_smul]
  rw [this]
  exact hb.comp (h hWU hWV)

end Frame



/-- An actual rank-one basis on every affine subopen gives a frame on all
subopens by the sheaf gluing theorem; this does not assume a frame. -/
theorem isFrameOn_of_forall_exists_basis_one
    {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (e : Fin 1 → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
      ∃ b : Module.Basis (Fin 1) Γ(X, W) Γ(M, W),
        ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    IsFrameOn (e 0) U := by
  have hall := forall_exists_basis_map_eq_of_forall_isAffineOpen M e he
  intro W hWU _
  obtain ⟨b, hb⟩ := hall W hWU
  rw [← hb 0]
  constructor
  · intro a a' h
    have h' := congrArg (fun x => b.repr x 0) h
    simpa using h'
  · intro x
    refine ⟨b.repr x 0, ?_⟩
    simpa only [Fin.sum_univ_one] using b.sum_repr x

end AlgebraicGeometry.Scheme.Modules
end

