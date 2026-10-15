module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Lean.Elab.Tactic.Omega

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

end ArithCoh.ExtRes
