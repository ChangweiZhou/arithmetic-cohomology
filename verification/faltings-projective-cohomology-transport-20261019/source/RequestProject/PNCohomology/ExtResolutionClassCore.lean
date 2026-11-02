module

public import RequestProject.PNCohomology.ExtResolutionStagesCore

/-! Original positive Cech-to-Ext comparison declarations on the existing resolution and cochains.
Verification status is recorded by source-bound receipts under verification/.
This cut does not assert smart-truncation exactness, finite models or signed determinant coherence. -/

@[expose] public section
noncomputable section
universe w v u
namespace ArithCoh.ExtRes
open CategoryTheory Limits Abelian
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ℕ → C) (d : ∀ p, K (p + 1) ⟶ K p) (dd : ∀ p, d (p + 1) ≫ d p = 0)
variable [HasExt.{w} C] (hepi : ∀ p, Epi (π K d dd p))
include hepi

/-- The extension class of `0 → Z (p+1) → K (p+1) → Z p → 0`. -/
abbrev δ (p : ℕ) : Ext (Z K d dd p) (Z K d dd (p + 1)) 1 := (S_shortExact K d dd hepi p).extClass

/-- The iterated extension class `E q ∈ Ext^q(K 0, Z q)`. -/
def E : (q : ℕ) → Ext (K 0) (Z K d dd q) q
  | 0 => Ext.mk₀ (𝟙 _)
  | q + 1 => (E q).comp (δ K d dd hepi q) rfl

variable {F : C}

/-- The class of a morphism `Z q ⟶ F`. -/
def Φ (q : ℕ) (φ : Z K d dd q ⟶ F) : Ext (K 0) F q := (E K d dd hepi q).comp (Ext.mk₀ φ) (add_zero q)

lemma Φ_add (q : ℕ) (φ φ' : Z K d dd q ⟶ F) :
    Φ K d dd hepi q (φ + φ') = Φ K d dd hepi q φ + Φ K d dd hepi q φ' := by
  simp only [Φ, Ext.mk₀_add, Ext.comp_add]

lemma Φ_comp (q : ℕ) (φ : Z K d dd q ⟶ F) {G : C} (f : F ⟶ G) :
    Φ K d dd hepi q (φ ≫ f) = (Φ K d dd hepi q φ).comp (Ext.mk₀ f) (add_zero q) := by
  simp only [Φ]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma Φ_succ (m : ℕ) (φ : Z K d dd (m + 1) ⟶ F) :
    Φ K d dd hepi (m + 1) φ =
      (E K d dd hepi m).comp ((δ K d dd hepi m).comp (Ext.mk₀ φ) (add_zero 1)) rfl := by
  simp only [Φ, E]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

omit [HasExt.{w} C] in
/-- Factorisation of a cocycle through `π`. -/
def lift (m : ℕ) (c : K (m + 1) ⟶ F) (hc : ι K d dd m ≫ c = 0) : Z K d dd m ⟶ F :=
  (S_shortExact K d dd hepi m).exact.desc c hc

omit [HasExt.{w} C] in
lemma π_lift (m : ℕ) (c : K (m + 1) ⟶ F) (hc : ι K d dd m ≫ c = 0) :
    π K d dd m ≫ lift K d dd hepi m c hc = c :=
  (S_shortExact K d dd hepi m).exact.g_desc c hc

omit [HasExt.{w} C] in
lemma ι_comp_eq_zero (m : ℕ) (c : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0) :
    ι K d dd (m + 1) ≫ c = 0 := by
  haveI := hepi (m + 2)
  apply (cancel_epi (π K d dd (m + 2))).1
  rw [← Category.assoc, π_ι, hc, comp_zero]

/-- **The comparison map**: a cocycle `c : K (m+2) ⟶ F` (`d (m+2) ≫ c = 0`) gives a class in
`Ext^{m+1}(K 0, F)`. -/
def extMap (m : ℕ) (c : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0) : Ext (K 0) F (m + 1) :=
  Φ K d dd hepi (m + 1) (lift K d dd hepi (m + 1) c (ι_comp_eq_zero K d dd hepi m c hc))

omit [HasExt.{w} C] in
lemma lift_unique (m : ℕ) (c : K (m + 1) ⟶ F) (hc : ι K d dd m ≫ c = 0) (φ : Z K d dd m ⟶ F)
    (hφ : π K d dd m ≫ φ = c) : lift K d dd hepi m c hc = φ := by
  haveI := hepi m
  apply (cancel_epi (π K d dd m)).1
  rw [π_lift, hφ]

lemma extMap_add (m : ℕ) (c c' : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0)
    (hc' : d (m + 2) ≫ c' = 0) :
    extMap K d dd hepi m (c + c') (by rw [Preadditive.comp_add, hc, hc', add_zero]) =
      extMap K d dd hepi m c hc + extMap K d dd hepi m c' hc' := by
  simp only [extMap]
  rw [← Φ_add]
  congr 1
  apply lift_unique
  rw [Preadditive.comp_add, π_lift, π_lift]

/-- **Naturality** of the comparison map in the coefficient object. -/
lemma extMap_comp (m : ℕ) (c : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0) {G : C} (f : F ⟶ G) :
    extMap K d dd hepi m (c ≫ f) (by rw [← Category.assoc, hc, zero_comp]) =
      (extMap K d dd hepi m c hc).comp (Ext.mk₀ f) (add_zero _) := by
  simp only [extMap]
  rw [← Φ_comp]
  congr 1
  apply lift_unique
  rw [← Category.assoc, π_lift]

end ArithCoh.ExtRes
