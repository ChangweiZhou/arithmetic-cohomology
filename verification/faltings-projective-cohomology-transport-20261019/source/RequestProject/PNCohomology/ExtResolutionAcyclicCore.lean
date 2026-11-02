module

public import RequestProject.PNCohomology.ExtResolutionClassCore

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
variable {F : C}

variable (hF : ∀ p j, 0 < j → ∀ x : Ext (K (p + 1)) F j, x = 0)
include hF

lemma shift_bijective (p j n : ℕ) (hj : 0 < j) (h : 1 + j = n) :
    Function.Bijective (fun x : Ext (Z K d dd (p + 1)) F j => (δ K d dd hepi p).comp x h) := by
  have hS := S_shortExact K d dd hepi p
  constructor
  · intro x y hxy
    have hx : (δ K d dd hepi p).comp (x - y) h = 0 := by
      simp only [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg]
      exact add_neg_eq_zero.2 hxy
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS F (x - y) h hx
    rw [hF p j hj x₂, Ext.comp_zero] at hx₂
    exact (sub_eq_zero.1 hx₂.symm)
  · intro y
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hS F y (hF p n (by omega) _) h
    exact ⟨x, hx⟩

lemma E_comp_bijective (m j n : ℕ) (hj : 0 < j) (h : m + j = n) :
    Function.Bijective (fun x : Ext (Z K d dd m) F j => (E K d dd hepi m).comp x h) := by
  induction m generalizing j n with
  | zero =>
    obtain rfl : n = j := by omega
    have : (fun x : Ext (Z K d dd 0) F n => (E K d dd hepi 0).comp x h) = id := by
      funext x
      exact Ext.mk₀_id_comp x
    rw [this]
    exact Function.bijective_id
  | succ m ih =>
    have e : (fun x : Ext (Z K d dd (m + 1)) F j => (E K d dd hepi (m + 1)).comp x h) =
        (fun y : Ext (Z K d dd m) F (j + 1) => (E K d dd hepi m).comp y (by omega)) ∘
          (fun x : Ext (Z K d dd (m + 1)) F j => (δ K d dd hepi m).comp x (add_comm 1 j)) := by
      funext x
      simp only [E, Function.comp_apply]
      exact Ext.comp_assoc _ _ _ _ _ (by omega)
    rw [e]
    exact (ih (j + 1) n (by omega) (by omega)).comp
      (shift_bijective K d dd hepi hF m j (j + 1) hj (add_comm 1 j))

/-- **Every class in `Ext^{m+1}(K 0, F)` is represented by a cocycle.** -/
theorem extMap_surjective (m : ℕ) (x : Ext (K 0) F (m + 1)) :
    ∃ (c : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0), extMap K d dd hepi m c hc = x := by
  obtain ⟨y, hy⟩ := (E_comp_bijective K d dd hepi hF m 1 (m + 1) one_pos rfl).2 x
  have hS := S_shortExact K d dd hepi m
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS F y (hF m 1 one_pos _) (add_zero 1)
  obtain ⟨φ, hφ⟩ := (Ext.mk₀_bijective _ _).2 z
  refine ⟨π K d dd (m + 1) ≫ φ, by rw [← Category.assoc, d_π, zero_comp], ?_⟩
  have e1 : extMap K d dd hepi m (π K d dd (m + 1) ≫ φ)
      (by rw [← Category.assoc, d_π, zero_comp]) = Φ K d dd hepi (m + 1) φ := by
    unfold extMap
    rw [lift_unique K d dd hepi (m + 1) _ _ φ rfl]
  rw [e1, Φ_succ, hφ, hz]
  exact hy

/-- **A cocycle represents `0` iff it is a coboundary.** -/
theorem extMap_eq_zero_iff (m : ℕ) (c : K (m + 2) ⟶ F) (hc : d (m + 2) ≫ c = 0) :
    extMap K d dd hepi m c hc = 0 ↔ ∃ ψ : K (m + 1) ⟶ F, c = d (m + 1) ≫ ψ := by
  have hS := S_shortExact K d dd hepi m
  set φ := lift K d dd hepi (m + 1) c (ι_comp_eq_zero K d dd hepi m c hc)
  have hφ : π K d dd (m + 1) ≫ φ = c := π_lift _ _ _ _ _ _ _
  simp only [extMap]
  rw [Φ_succ]
  change _ = 0 ↔ _
  rw [show (0 : Ext (K 0) F (m + 1)) = (E K d dd hepi m).comp (0 : Ext (Z K d dd m) F 1) rfl from
    (Ext.comp_zero _ _ _ _ _).symm]
  rw [(E_comp_bijective K d dd hepi hF m 1 (m + 1) one_pos rfl).1.eq_iff]
  constructor
  · intro h0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS F _ (add_zero 1) h0
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    refine ⟨ψ, ?_⟩
    have h3 : ι K d dd m ≫ ψ = φ := (Ext.mk₀_bijective _ _).1 hx₂
    rw [← hφ, ← h3, ← Category.assoc, π_ι]
  · rintro ⟨ψ, rfl⟩
    have : φ = ι K d dd m ≫ ψ := by
      haveI := hepi (m + 1)
      apply (cancel_epi (π K d dd (m + 1))).1
      rw [hφ, ← Category.assoc, π_ι]
    change (δ K d dd hepi m).comp (Ext.mk₀ φ) (add_zero 1) = 0
    rw [this, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    rw [show (δ K d dd hepi m).comp (Ext.mk₀ (ι K d dd m)) (add_zero 1) = 0 from
      hS.extClass_comp, Ext.zero_comp]

end ArithCoh.ExtRes
