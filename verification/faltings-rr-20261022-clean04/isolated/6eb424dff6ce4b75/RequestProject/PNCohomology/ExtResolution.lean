module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Lean.Elab.Tactic.Omega

/-!
# Iteration 3 (VII, abstract part): computing `Ext` by a resolution with `Ext`-acyclic terms

Let `C` be an abelian category and

  `⋯ → K 2 → K 1 → K 0`        (differentials `d p : K (p+1) ⟶ K p`, `d ∘ d = 0`)

a complex.  Put `Z 0 = K 0`, `π 0 = d 0`, and recursively `Z (p+1) = ker (π p)`,
`π (p+1) : K (p+2) ⟶ Z (p+1)` the factorisation of `d (p+1)`.

* `epi_π`: if `Hom(K •, I)` is exact for every injective `I` (and `d 0 ≫ g = 0 → g = 0`), then
  every `π p` is an epimorphism, so `0 → Z (p+1) → K (p+1) → Z p → 0` is short exact.
* `extMap`: for any `F`, a Čech-type cocycle `c : K (m+2) ⟶ F` (`d (m+2) ≫ c = 0`) defines a class
  in `Ext^{m+1}(K 0, F)` (Yoneda product with the iterated extension class of the short exact
  sequences).  It is additive and natural in `F` (`extMap_comp`).
* `extMap_surjective`, `extMap_eq_zero_iff`: if moreover `Ext^j(K (p+1), F) = 0` for all `j > 0`
  and all `p`, then every class is represented by a cocycle, and a cocycle represents `0` exactly
  when it is a coboundary `d (m+1) ≫ ψ`.

This is the all-degree comparison theorem in the form needed for the Čech complex of a finite
cover whose intersections have no higher cohomology.
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.ExtRes

open CategoryTheory Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ℕ → C) (d : ∀ p, K (p + 1) ⟶ K p) (dd : ∀ p, d (p + 1) ≫ d p = 0)

/-- The stages `(Z p, π p)` of the resolution. -/
def stage : (p : ℕ) → Σ Z : C, {π : K (p + 1) ⟶ Z // d (p + 1) ≫ π = 0}
  | 0 => ⟨K 0, d 0, dd 0⟩
  | p + 1 => ⟨kernel (stage p).2.1, kernel.lift _ (d (p + 1)) (stage p).2.2, by
      apply (cancel_mono (kernel.ι (stage p).2.1)).1
      rw [Category.assoc, kernel.lift_ι, dd, zero_comp]⟩

/-- `Z p`. -/
abbrev Z (p : ℕ) : C := (stage K d dd p).1

/-- `π p : K (p+1) ⟶ Z p`. -/
abbrev π (p : ℕ) : K (p + 1) ⟶ Z K d dd p := (stage K d dd p).2.1

/-- `ι p : Z (p+1) ⟶ K (p+1)`. -/
abbrev ι (p : ℕ) : Z K d dd (p + 1) ⟶ K (p + 1) := kernel.ι (π K d dd p)

lemma d_π (p : ℕ) : d (p + 1) ≫ π K d dd p = 0 := (stage K d dd p).2.2

lemma π_zero : π K d dd 0 = d 0 := rfl

lemma π_ι (p : ℕ) : π K d dd (p + 1) ≫ ι K d dd p = d (p + 1) := kernel.lift_ι _ _ _

lemma ι_π (p : ℕ) : ι K d dd p ≫ π K d dd p = 0 := kernel.condition _

lemma ι_d (p : ℕ) : ι K d dd p ≫ d p = 0 := by
  cases p with
  | zero => exact ι_π K d dd 0
  | succ p => rw [← π_ι K d dd p, ← Category.assoc, ι_π, zero_comp]

/-- The short complex `Z (p+1) → K (p+1) → Z p`. -/
abbrev S (p : ℕ) : ShortComplex C := ShortComplex.mk (ι K d dd p) (π K d dd p) (ι_π K d dd p)

/-! ### Epimorphism criterion -/

section Epi

variable [EnoughInjectives C]

/-- If `Hom(K •, I)` is exact for every injective `I`, every `π p` is an epimorphism. -/
theorem epi_π (h0 : ∀ (I : C) [Injective I] (g : K 0 ⟶ I), d 0 ≫ g = 0 → g = 0)
    (hex : ∀ (I : C) [Injective I] (p : ℕ) (g : K (p + 1) ⟶ I), d (p + 1) ≫ g = 0 →
      ∃ h : K p ⟶ I, g = d p ≫ h) (p : ℕ) : Epi (π K d dd p) := by
  have key : ∀ (I : C) [Injective I] (g : Z K d dd p ⟶ I), π K d dd p ≫ g = 0 → g = 0 := by
    intro I _ g hg
    cases p with
    | zero => exact h0 I g hg
    | succ p =>
      have hh := Injective.comp_factorThru g (ι K d dd p)
      set h := Injective.factorThru g (ι K d dd p)
      obtain ⟨h', hh'⟩ := hex I p h (by rw [← π_ι K d dd p, Category.assoc, hh, hg])
      rw [← hh, hh', ← Category.assoc, ι_d, zero_comp]
  refine Preadditive.epi_of_cancel_zero _ fun {R} g hg => ?_
  apply (cancel_mono (Injective.ι R)).1
  rw [zero_comp]
  exact key _ _ (by rw [← Category.assoc, hg, zero_comp])

end Epi

lemma S_shortExact (hepi : ∀ p, Epi (π K d dd p)) (p : ℕ) : (S K d dd p).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
    mono_f := by dsimp; infer_instance
    epi_g := hepi p }

/-! ### The comparison map -/

section Ext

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

/-! ### Dimension shifting -/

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

end Ext

end ArithCoh.ExtRes
