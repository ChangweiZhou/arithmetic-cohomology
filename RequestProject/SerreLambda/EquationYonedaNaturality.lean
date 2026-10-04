module

public import RequestProject.SerreLambda.RegularSequenceTopExt
public import RequestProject.BaseLinear.CechNaturality

/-!
# Yoneda naturality for maps of the existing equation resolution

A differential-compatible map of the existing `EquationTerm` complexes,
together with its actual augmentation map, restricts to the actual boundary
images and hence gives morphisms of every retained short exact row. The
existing naturality theorem for short exact extension classes then gives
naturality of their iterated Yoneda product and of the actual top Ext map.

The source equation family is `g`, the target is `f`. Thus a matrix with
`gᵢ = ∑ⱼ aᵢⱼ fⱼ` acts in this direction, and a top action by `r` gives
`u* generator_f = r • generator_g`. This file does not assume or assert a
matrix chain map or a determinant calculation; their concrete constructor
can apply these results once both compatibility proofs have been supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u

variable {B : Type u} [CommRing B] {n : ℕ}
variable (f g : Fin n → B)
variable (C : ∀ q, EquationTerm B n q →ₗ[B] EquationTerm B n q)
variable (hc : ∀ q, (equationDifferential f q).comp (C (q + 1)) =
  (C q).comp (equationDifferential g q))

/-- Restriction of the actual degree-q map to the actual boundary image.
The image witness is transported by the next actual degree map. -/
def equationImageMap (q : ℕ) : EquationImage g q →ₗ[B] EquationImage f q :=
  ((C q).comp (EquationImage g q).subtype).codRestrict _ (fun x => by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨C (q + 1) y, ?_⟩
    change equationDifferential f q (C (q + 1) y) = C q x.val
    simpa only [LinearMap.comp_apply, hy] using LinearMap.congr_fun (hc q) y)

@[simp] theorem equationImageMap_val (q : ℕ) (x : EquationImage g q) :
    (equationImageMap f g C hc q x).val = C q x.val := rfl

variable (u : equationSyzygy g 0 ⟶ equationSyzygy f 0)
variable (haug : (equationAugmentation f).comp (C 0) =
  u.hom.comp (equationAugmentation g))

/-- The given augmentation map in degree zero and the induced actual-image
maps in every positive syzygy degree. -/
def equationSyzygyMap : ∀ q, equationSyzygy g q ⟶ equationSyzygy f q
  | 0 => u
  | q + 1 => ModuleCat.ofHom (equationImageMap f g C hc q)

@[simp] theorem equationSyzygyMap_zero : equationSyzygyMap f g C hc u 0 = u := rfl

/-- A chain map and its augmentation give a morphism of each retained row.
Both short complexes are the original ones used to define `equationExtension`. -/
def equationResolutionRowMap (q : ℕ) :
    equationResolutionRow g q ⟶ equationResolutionRow f q where
  τ₁ := equationSyzygyMap f g C hc u (q + 1)
  τ₂ := ModuleCat.ofHom (C q)
  τ₃ := equationSyzygyMap f g C hc u q
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases q with
    | zero => exact LinearMap.congr_fun haug x
    | succ q =>
      apply Subtype.ext
      exact LinearMap.congr_fun (hc q) x

include haug in
/-- Naturality of the actual iterated extension class, proved by induction
through all retained rows using the existing short-exact-class naturality. -/
theorem equationExtension_naturality
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g) (q : ℕ) :
    (equationExtension g hg q).comp
        (Ext.mk₀ (equationSyzygyMap f g C hc u q)) (add_zero q) =
      (Ext.mk₀ u).comp (equationExtension f hf q) (zero_add q) := by
  induction q with
  | zero => simp [equationExtension]
  | succ q ih =>
    have hrow := ArithCoh.SheafCoh.extClass_naturality
      (equationResolutionRow_shortExact g hg q)
      (equationResolutionRow_shortExact f hf q)
      (equationResolutionRowMap f g C hc u haug q)
    change (equationResolutionRow_shortExact g hg q).extClass.comp
        (Ext.mk₀ (equationSyzygyMap f g C hc u (q + 1))) (add_zero 1) =
      (Ext.mk₀ (equationSyzygyMap f g C hc u q)).comp
        (equationResolutionRow_shortExact f hf q).extClass (zero_add 1) at hrow
    rw [equationExtension, Ext.comp_assoc_of_third_deg_zero, hrow,
      ← Ext.comp_assoc_of_second_deg_zero, ih]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

include haug in
/-- Pullback of the actual Ext representative is precomposition by the
induced actual-syzygy map. -/
theorem equationExtensionMap_naturality
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (q : ℕ) (T : ModuleCat B) (φ : equationSyzygy f q ⟶ T) :
    (Ext.mk₀ u).comp (equationExtensionMap f hf q T φ) (zero_add q) =
      equationExtensionMap g hg q T (equationSyzygyMap f g C hc u q ≫ φ) := by
  rw [equationExtensionMap_apply, equationExtensionMap_apply,
    ← Ext.comp_assoc_of_third_deg_zero,
    ← equationExtension_naturality f g C hc u haug hf hg q,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- The actual top-image isomorphism commutes with the actual top degree
map. This records the chain-map direction before any dualization. -/
theorem equationTopImageEquiv_naturality
    {k : ℕ} (f g : Fin (k + 1) → B)
    (C : ∀ q, EquationTerm B (k + 1) q →ₗ[B] EquationTerm B (k + 1) q)
    (hc : ∀ q, (equationDifferential f q).comp (C (q + 1)) =
      (C q).comp (equationDifferential g q))
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g)
    (x : EquationTerm B (k + 1) (k + 1)) :
    equationImageMap f g C hc k (equationTopImageEquiv g hg x) =
      equationTopImageEquiv f hf (C (k + 1) x) := by
  apply Subtype.ext
  exact (LinearMap.congr_fun (hc k) x).symm

/-- The top cochain comparison uses the same contravariant precomposition
as the actual top degree map, with no extra sign or scalar. -/
theorem equationTopSyzygyHomEquiv_naturality
    {k : ℕ} (f g : Fin (k + 1) → B)
    (C : ∀ q, EquationTerm B (k + 1) q →ₗ[B] EquationTerm B (k + 1) q)
    (hc : ∀ q, (equationDifferential f q).comp (C (q + 1)) =
      (C q).comp (equationDifferential g q))
    (u : equationSyzygy g 0 ⟶ equationSyzygy f 0)
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g)
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    equationSyzygyMap f g C hc u (k + 1) ≫ equationTopSyzygyHomEquiv f hf φ =
      equationTopSyzygyHomEquiv g hg (φ.comp (C (k + 1))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change φ ((equationTopImageEquiv f hf).symm (equationImageMap f g C hc k x)) =
    φ (C (k + 1) ((equationTopImageEquiv g hg).symm x))
  obtain ⟨y, rfl⟩ := (equationTopImageEquiv g hg).surjective x
  rw [equationTopImageEquiv_naturality f g C hc hf hg,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Naturality of the actual top Ext comparison for a differential- and
augmentation-compatible map of the existing equation resolution. -/
theorem equationTopExtMap_naturality
    {k : ℕ} (f g : Fin (k + 1) → B)
    (C : ∀ q, EquationTerm B (k + 1) q →ₗ[B] EquationTerm B (k + 1) q)
    (hc : ∀ q, (equationDifferential f q).comp (C (q + 1)) =
      (C q).comp (equationDifferential g q))
    (u : equationSyzygy g 0 ⟶ equationSyzygy f 0)
    (haug : (equationAugmentation f).comp (C 0) =
      u.hom.comp (equationAugmentation g))
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g)
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    (Ext.mk₀ u).comp (equationTopExtMap f hf φ) (zero_add (k + 1)) =
      equationTopExtMap g hg (φ.comp (C (k + 1))) := by
  change (Ext.mk₀ u).comp
      (equationExtensionMap f hf (k + 1) (ModuleCat.of B B)
        (equationTopSyzygyHomEquiv f hf φ)) (zero_add (k + 1)) = _
  rw [equationExtensionMap_naturality f g C hc u haug hf hg,
    equationTopSyzygyHomEquiv_naturality f g C hc u hf hg]
  rfl

/-- On the rank-one actual top term, the action on the recorded generator
fixes the entire cochain action, and hence its scalar orientation. -/
theorem equationTopCochain_comp_of_generator
    {k : ℕ} (L : EquationTerm B k k →ₗ[B] EquationTerm B k k) (r : B)
    (hL : L (equationTopGenerator B k) = r • equationTopGenerator B k)
    (φ : EquationHomTerm B k k) : φ.comp L = r • φ := by
  apply (equationTopHomEquiv B k).injective
  change φ (L (equationTopGenerator B k)) = (r • φ) (equationTopGenerator B k)
  rw [hL, map_smul]
  rfl

/-- If the actual top degree map scales the recorded top generator by r,
pullback of the actual Yoneda generator scales by exactly r. In particular,
the concrete matrix chain map may supply its proved determinant action. -/
theorem equationTopExtGenerator_naturality
    {k : ℕ} (f g : Fin (k + 1) → B)
    (C : ∀ q, EquationTerm B (k + 1) q →ₗ[B] EquationTerm B (k + 1) q)
    (hc : ∀ q, (equationDifferential f q).comp (C (q + 1)) =
      (C q).comp (equationDifferential g q))
    (u : equationSyzygy g 0 ⟶ equationSyzygy f 0)
    (haug : (equationAugmentation f).comp (C 0) =
      u.hom.comp (equationAugmentation g))
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g)
    (r : B)
    (htop : C (k + 1) (equationTopGenerator B (k + 1)) =
      r • equationTopGenerator B (k + 1)) :
    (Ext.mk₀ u).comp (equationTopExtGenerator f hf) (zero_add (k + 1)) =
      r • equationTopExtGenerator g hg := by
  rw [equationTopExtGenerator, equationTopExtMap_naturality f g C hc u haug hf hg,
    equationTopCochain_comp_of_generator (C (k + 1)) r htop, map_smul]
  rfl

end ArithCoh.SerreLambda
