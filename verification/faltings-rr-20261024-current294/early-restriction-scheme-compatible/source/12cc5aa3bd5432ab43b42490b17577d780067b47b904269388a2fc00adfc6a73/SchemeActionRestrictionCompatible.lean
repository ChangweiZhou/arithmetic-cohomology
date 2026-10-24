module

public import RequestProject.BaseLinear.SchemeActionCore
public import RequestProject.BaseLinear.SheafActionRestrictionCompatible
public import RequestProject.Curves.LineBundleCech

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom ArithCoh.SheafCoh
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable (φ : R →+* Γ(X, ⊤)) (L : X.Modules) (𝔘 : FiniteAffineCover X)

/-- **(B5) The actual Čech complex of `L` on `𝔘`, `R`-linearly**: `C⁰(𝔘, L) →ₗ[R] Ž¹(𝔘, L)`. -/
abbrev cechComplexR : RC0 (baseAction φ L) 𝔘.U →ₗ[R] RZ1 (baseAction φ L) 𝔘.U :=
  cechD0ZR (baseAction φ L) 𝔘.U

/-- **(B3), degree 0, schemes.** `ker(cechComplexR) ≃ₗ[R] H⁰(X, L)`. -/
def cechComplexR_H0_sheaf : TwoTermH0 (cechComplexR φ L 𝔘) ≃ₗ[R] HR φ L 0 :=
  cechH0_linearEquiv (baseAction φ L) 𝔘.le_top' 𝔘.top_le

/-- `Γ(W, 𝒪_X)` as an `R`-module through `φ`. -/
def ΓR (_φ : R →+* Γ(X, ⊤)) (W : X.Opens) : Type u := Γ(X, W)

instance (W : X.Opens) : CommRing (ΓR φ W) := inferInstanceAs (CommRing Γ(X, W))
instance (W : X.Opens) : Algebra R (ΓR φ W) := (baseSecHom φ W).toAlgebra

lemma ΓR_smul_def {W : X.Opens} (r : R) (a : ΓR φ W) :
    r • a = (@HMul.hMul _ _ _ instHMul (baseSec φ W r) a : Γ(X, W)) := rfl

variable {κ : Type u} (W : κ → X.Opens)

/-- Coordinate `0`-cochains as an `R`-module. -/
abbrev RCoord0 : Type u := ∀ i, ΓR φ (W i)

variable {L W}

/-- The local frames identify the actual `0`-cochains of `L` with coordinate cochains,
`R`-linearly. -/
def frameC0R (A : ∀ i, ModuleTrivialOn L (W i)) : RC0 (baseAction φ L) W ≃ₗ[R] RCoord0 φ W :=
  { frameC0 A with
    map_smul' := fun r b => by
      ext i
      change (A i).e (W i) le_rfl ((baseAct φ L r).val.app (op (W i)) (b i)) =
        baseSec φ (W i) r * (A i).e (W i) le_rfl (b i)
      rw [baseAct_app, LinearEquiv.map_smul, smul_eq_mul] }


end ArithCoh.Curves
