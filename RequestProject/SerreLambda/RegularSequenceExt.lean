module

public import RequestProject.SerreLambda.RegularSequenceDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Actual extension classes of the finite equation resolution

Every short exact row below is the constructed image row or the actual
quotient augmentation row. Their Yoneda products are elements of Mathlib's
categorical Ext. No Hom quotient is renamed Ext, and no missing terminal
syzygy is suppressed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u

variable {B : Type u} [CommRing B] {n : ℕ}

/-- Exactness at the actual last free term and the proved zero next term
make the top differential injective. -/
theorem equationDifferential_top_injective (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    Function.Injective (equationDifferential f n) := by
  intro x y hxy
  have hz : equationDifferential f n (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨w, hw⟩ := equationDifferential_exact f hf n (x - y) hz
  letI := equationTerm_subsingleton B (n + 1) (n + 2) (by omega)
  apply sub_eq_zero.mp
  rw [← hw, Subsingleton.elim w 0, map_zero]

/-- The last free term identifies with its actual image, by its actual
top differential, not by a rank comparison. -/
def equationTopImageEquiv (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    EquationTerm B (n + 1) (n + 1) ≃ₗ[B] EquationImage f n :=
  LinearEquiv.ofBijective (equationDifferential f n).rangeRestrict
    ⟨fun _ _ h => equationDifferential_top_injective f hf (congrArg Subtype.val h),
      (equationDifferential f n).surjective_rangeRestrict⟩

/-- Actual syzygies, starting at the actual equation quotient. -/
def equationSyzygy (f : Fin n → B) : ℕ → ModuleCat B
  | 0 => ModuleCat.of B (B ⧸ Ideal.span (Set.range f))
  | q + 1 => ModuleCat.of B (EquationImage f q)

/-- Every resolution projection has its actual image as codomain. -/
def equationResolutionProjection (f : Fin n → B) :
    ∀ q, ModuleCat.of B (EquationTerm B n q) ⟶ equationSyzygy f q
  | 0 => ModuleCat.ofHom (equationAugmentation f)
  | q + 1 => ModuleCat.ofHom (equationDifferential f q).rangeRestrict

/-- The inclusion of the actual next syzygy into the actual free term. -/
def equationResolutionInclusion (f : Fin n → B) (q : ℕ) :
    equationSyzygy f (q + 1) ⟶ ModuleCat.of B (EquationTerm B n q) :=
  ModuleCat.ofHom (EquationImage f q).subtype

theorem equationResolutionInclusion_projection (f : Fin n → B) (q : ℕ) :
    equationResolutionInclusion f q ≫ equationResolutionProjection f q = 0 := by
  cases q with
  | zero => exact (equationQuotientRow f).zero
  | succ q => exact (equationImageRow f q).zero

/-- The retained short exact resolution row, uniformly indexed from zero. -/
def equationResolutionRow (f : Fin n → B) (q : ℕ) : ShortComplex (ModuleCat B) :=
  ShortComplex.mk (equationResolutionInclusion f q) (equationResolutionProjection f q)
    (equationResolutionInclusion_projection f q)

theorem equationResolutionRow_shortExact (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) :
    (equationResolutionRow f q).ShortExact := by
  cases q with
  | zero => exact equationQuotientRow_shortExact f
  | succ q => exact equationImageRow_shortExact f hf q

/-- The actual iterated extension class of the first q retained rows. -/
def equationExtension (f : Fin n → B) (hf : RegularEquationFamily n f) :
    ∀ q, Ext (equationSyzygy f 0) (equationSyzygy f q) q
  | 0 => Ext.mk₀ (𝟙 _)
  | q + 1 => (equationExtension f hf q).comp
      (equationResolutionRow_shortExact f hf q).extClass rfl

/-- A map from the actual q-th syzygy to a coefficient module defines an
actual Ext class by the iterated extension product. -/
def equationExtensionMap (f : Fin n → B) (hf : RegularEquationFamily n f)
    (q : ℕ) (T : ModuleCat B) :
    (equationSyzygy f q ⟶ T) →ₗ[B] Ext (equationSyzygy f 0) T q where
  toFun φ := (equationExtension f hf q).comp (Ext.mk₀ φ) (add_zero q)
  map_add' φ ψ := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' r φ := by
    rw [Ext.mk₀_smul, Ext.comp_smul]
    rfl

@[simp] theorem equationExtensionMap_apply (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (T : ModuleCat B)
    (φ : equationSyzygy f q ⟶ T) :
    equationExtensionMap f hf q T φ =
      (equationExtension f hf q).comp (Ext.mk₀ φ) (add_zero q) := rfl

theorem equationTerm_ext_eq_zero (q j : ℕ) (hj : 0 < j) (T : ModuleCat B)
    (e : Ext (ModuleCat.of B (EquationTerm B n q)) T j) : e = 0 := by
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ j => exact e.eq_zero_of_projective

/-- Dimension shifting uses the actual next short exact row, whose middle
term is proved finite free. -/
theorem equationRow_ext_shift_bijective (f : Fin n → B)
    (hf : RegularEquationFamily n f) (p j k : ℕ) (hj : 0 < j) (h : 1 + j = k)
    (T : ModuleCat B) :
    Function.Bijective (fun e : Ext (equationSyzygy f (p + 1)) T j =>
      (equationResolutionRow_shortExact f hf p).extClass.comp e h) := by
  have hS := equationResolutionRow_shortExact f hf p
  constructor
  · intro x y hxy
    have hz : hS.extClass.comp (x - y) h = 0 := by
      simp only [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg]
      exact add_neg_eq_zero.2 hxy
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS T (x - y) h hz
    rw [equationTerm_ext_eq_zero p j hj T z, Ext.comp_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS T x
      (equationTerm_ext_eq_zero p k (by omega) T _) h
    exact ⟨y, hy⟩

/-- Iteration includes every one of the first m actual short exact rows. -/
theorem equationExtension_comp_bijective (f : Fin n → B)
    (hf : RegularEquationFamily n f) (m j k : ℕ) (hj : 0 < j) (h : m + j = k)
    (T : ModuleCat B) :
    Function.Bijective (fun e : Ext (equationSyzygy f m) T j =>
      (equationExtension f hf m).comp e h) := by
  induction m generalizing j k with
  | zero =>
    obtain rfl : k = j := by omega
    have he : (fun e : Ext (equationSyzygy f 0) T k =>
        (equationExtension f hf 0).comp e h) = id := by
      funext e
      exact Ext.mk₀_id_comp e
    rw [he]
    exact Function.bijective_id
  | succ m ih =>
    have he : (fun e : Ext (equationSyzygy f (m + 1)) T j =>
        (equationExtension f hf (m + 1)).comp e h) =
        (fun e' : Ext (equationSyzygy f m) T (j + 1) =>
          (equationExtension f hf m).comp e' (by omega)) ∘
        (fun e : Ext (equationSyzygy f (m + 1)) T j =>
          (equationResolutionRow_shortExact f hf m).extClass.comp e (add_comm 1 j)) := by
      funext e
      simp only [equationExtension, Function.comp_apply]
      exact Ext.comp_assoc _ _ _ _ _ (by omega)
    rw [he]
    exact (ih (j + 1) k (by omega) (by omega)).comp
      (equationRow_ext_shift_bijective f hf m j (j + 1) hj (add_comm 1 j) T)

theorem equationExtensionMap_succ (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (T : ModuleCat B)
    (φ : equationSyzygy f (q + 1) ⟶ T) :
    equationExtensionMap f hf (q + 1) T φ =
      (equationExtension f hf q).comp
        ((equationResolutionRow_shortExact f hf q).extClass.comp (Ext.mk₀ φ) (add_zero 1))
        rfl := by
  simp only [equationExtensionMap_apply, equationExtension]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

/-- Every actual Ext class is represented by a map from the actual syzygy.
Surjectivity is proved through the complete retained sequence of rows. -/
theorem equationExtensionMap_surjective (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (T : ModuleCat B) :
    Function.Surjective (equationExtensionMap f hf (q + 1) T) := by
  intro x
  obtain ⟨y, hy⟩ := (equationExtension_comp_bijective f hf q 1 (q + 1)
    one_pos rfl T).surjective x
  have hS := equationResolutionRow_shortExact f hf q
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS T y
    (equationTerm_ext_eq_zero q 1 one_pos T _) (add_zero 1)
  obtain ⟨φ, hφ⟩ := (Ext.mk₀_bijective _ _).surjective z
  refine ⟨φ, ?_⟩
  rw [equationExtensionMap_succ, hφ, hz]
  exact hy

/-- The kernel consists exactly of restrictions from the preceding actual
free term. This is the relation that will connect Hom coboundaries to Ext. -/
theorem equationExtensionMap_eq_zero_iff (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (T : ModuleCat B)
    (φ : equationSyzygy f (q + 1) ⟶ T) :
    equationExtensionMap f hf (q + 1) T φ = 0 ↔
      ∃ ψ : ModuleCat.of B (EquationTerm B n q) ⟶ T,
        equationResolutionInclusion f q ≫ ψ = φ := by
  have hS := equationResolutionRow_shortExact f hf q
  rw [equationExtensionMap_succ]
  rw [show (0 : Ext (equationSyzygy f 0) T (q + 1)) =
      (equationExtension f hf q).comp (0 : Ext (equationSyzygy f q) T 1) rfl from
    (Ext.comp_zero _ _ _ _ _).symm]
  rw [(equationExtension_comp_bijective f hf q 1 (q + 1) one_pos rfl T).injective.eq_iff]
  constructor
  · intro hz
    obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hS T _ (add_zero 1) hz
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
    rw [Ext.mk₀_comp_mk₀] at he
    exact ⟨ψ, (Ext.mk₀_bijective _ _).injective he⟩
  · rintro ⟨ψ, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    rw [show hS.extClass.comp (Ext.mk₀ (equationResolutionInclusion f q)) (add_zero 1) = 0 from
      hS.extClass_comp, Ext.zero_comp]

end ArithCoh.SerreLambda
