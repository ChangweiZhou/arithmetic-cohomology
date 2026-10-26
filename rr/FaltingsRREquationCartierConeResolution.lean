import FaltingsRREquationResolutionExtCoordinate
import FaltingsRRAddedEquationTopExtBoundary

/-! SOURCE ONLY / UNCOMPILED.

The retained appended-family cone is already the recursive equation complex:
its degree-zero term is old K₀, its positive term is old K_(q+1) × old K_q,
and its differential is (d x + t y, -d y). This file packages precisely that
existing object and its existing quotient augmentation as a resolution Hom.
It does not construct a second cone, select a comparison, change an order,
or identify the original localized P/Q resolution by an assumption.
-/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
universe u
variable {B : Type u} [CommRing B] {n : ℕ}
  (F : Fin (n+1) → B) (hF : RegularEquationFamily (n+1) F)

/-- The existing recursive cone, with no new term or differential data. -/
abbrev appendedCartierCone : ChainComplex (ModuleCat B) ℕ :=
  equationChainComplex F

/-- These are the retained old degree-zero terms, literally. -/
theorem appendedCartierCone_X_zero :
    (appendedCartierCone F).X 0 = ModuleCat.of B (EquationTerm B n 0) := rfl

/-- The old-resolution term comes first; its shifted copy comes second. -/
theorem appendedCartierCone_X_succ (q : ℕ) :
    (appendedCartierCone F).X (q+1) =
      ModuleCat.of B (EquationTerm B n (q+1) × EquationTerm B n q) := rfl

@[simp] theorem appendedCartierCone_d_zero
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    (appendedCartierCone F).d 1 0 (x,y) =
      equationDifferential (oldEquations F) 0 x + F (Fin.last n) • y := by
  rw [equationChainComplex_d]
  exact equationDifferential_succ_zero F x y

/-- The lower block has the original negative differential, not a rephasing. -/
@[simp] theorem appendedCartierCone_d_succ (q : ℕ)
    (x : EquationTerm B n (q+2)) (y : EquationTerm B n (q+1)) :
    (appendedCartierCone F).d (q+2) (q+1) (x,y) =
      (equationDifferential (oldEquations F) (q+1) x + F (Fin.last n) • y,
        -equationDifferential (oldEquations F) q y) := by
  rw [equationChainComplex_d]
  exact equationDifferential_succ_succ F x y

/-- Its augmentation is the literal quotient by all equations. -/
abbrev appendedCartierConeAugmentation :
    appendedCartierCone F ⟶ (ChainComplex.single₀ (ModuleCat B)).obj
      (equationSyzygy F 0) := equationChainAugmentation F

@[simp] theorem appendedCartierConeAugmentation_f_zero :
    (appendedCartierConeAugmentation F).f 0 =
      ModuleCat.ofHom (equationAugmentation F) :=
  equationChainAugmentation_f_zero F

/-- This also records the prescribed Cartier quotient, without a free
augmentation compatibility condition. -/
theorem appendedCartierConeAugmentation_cartier (x : EquationTerm B n 0) :
    (appendedCartierConeAugmentation F).f 0 x =
      cartierProjection F (equationAugmentation (oldEquations F) x) :=
  (cartierProjection_augmentation F x).symm

/-- Projectivity and exactness are the existing equation-resolution bodies. -/
abbrev appendedCartierConeProjectiveResolution : ProjectiveResolution (equationSyzygy F 0) :=
  equationChainProjectiveResolution F hF

/-- The actual prescribed comparison has identity components. Both resolutions
have the same recursive terms, differential and original augmentation. -/
def appendedCartierConeToEquation : ProjectiveResolution.Hom
    (appendedCartierConeProjectiveResolution F hF)
    (equationChainProjectiveResolution F hF) (𝟙 (equationSyzygy F 0)) where
  hom := 𝟙 (equationChainComplex F)
  hom_f_zero_comp_π_f_zero := by simp

@[simp] theorem appendedCartierConeToEquation_f (q : ℕ) :
    (appendedCartierConeToEquation F hF).hom.f q =
      𝟙 (ModuleCat.of B (EquationTerm B (n+1) q)) := rfl

/-- The complete augmentation square of that Hom, not merely its top term. -/
theorem appendedCartierConeToEquation_augmentation :
    (appendedCartierConeToEquation F hF).hom ≫
        (equationChainProjectiveResolution F hF).π =
      (appendedCartierConeProjectiveResolution F hF).π ≫
        (ChainComplex.single₀ (ModuleCat B)).map (𝟙 (equationSyzygy F 0)) :=
  (appendedCartierConeToEquation F hF).hom_comp_π

/-- The exact cochain carried by the old signed projection. The derived
extMk sign and the retained recursive projection sign are BOTH displayed. -/
theorem appendedCartierCone_top_extMk :
    (appendedCartierConeProjectiveResolution F hF).extMk
      (ModuleCat.ofHom (appendedTopCochain (B := B) (n := n))) (n+2) rfl
      (equationChainProjectiveResolution_top_closed F hF _) =
    ((Nat.choose (n+2) 2 : ℕ) : ℤ).negOnePow •
      ((-1 : B)^n • equationTopExtGenerator F hF) := by
  exact (equationChainProjectiveResolution_top_extMk_map F hF
    (appendedTopCochain (B := B) (n := n))).trans
      (congrArg (fun z => ((Nat.choose (n+2) 2 : ℕ) : ℤ).negOnePow • z)
        (appendedTopExt_representative F hF))

end ArithCoh.Faltings.RRExtraEquation
