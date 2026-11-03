module

public import RequestProject.BaseLinear.CechLinearCore
public import RequestProject.BaseLinear.SchemeActionCore
public import RequestProject.BaseLinear.SectionRingScalarCore
public import RequestProject.Curves.FiniteAffineCoverCore

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}} {κ : Type u} {W : κ → X.Opens}

variable (W) in
/-- Coordinate `0`-cochains `∏ Γ(Wᵢ, 𝒪)`. -/
abbrev CoordC0 : Type u := ∀ i, Γ(X, W i)
variable {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i))

/-- `0`-cochains of `L` written in the local frames. -/
def frameC0 : CechC0 (X := X.toTopCat) (modAb L) W ≃+ CoordC0 W :=
  AddEquiv.piCongrRight fun i => ((A i).e (W i) le_rfl).toAddEquiv

@[simp] lemma frameC0_apply (b : CechC0 (X := X.toTopCat) (modAb L) W) (i : κ) :
    frameC0 A b i = (A i).e (W i) le_rfl (b i) := rfl

end ArithCoh.Curves

namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable (φ : R →+* Γ(X, ⊤))
variable {κ : Type u} (W : κ → X.Opens)

/-- Coordinate `0`-cochains as an `R`-module. -/
abbrev RCoord0 : Type u := ∀ i, ΓR φ (W i)
variable {W} {L : X.Modules}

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
