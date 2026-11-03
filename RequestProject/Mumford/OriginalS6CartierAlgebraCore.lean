module

public import RequestProject.RelativeCanonical.LCIAtlasCore
public import RequestProject.DRR.Divisor.RelativeCartierCore
public import RequestProject.BaseLinear.SchemeActionCore

/-! Candidate: the same original finite Cartier algebra, with finiteness derived
from its actual structural morphism, avoiding ambient curve cohomology. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

noncomputable def originalCartierAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance originalCartierAlgebraInstance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

theorem originalCartierAlgebra_finite : Module.Finite (𝓞 K) Γ(E.D, ⊤) := by
  change (baseHom (E.ι ≫ C.f)).Finite
  exact ((E.ι ≫ C.f).finite_app ⊤ (isAffineOpen_top _)).comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv).surjective)

end ArithCoh.Mumford.OriginalS6Divisor
