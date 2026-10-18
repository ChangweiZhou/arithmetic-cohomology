import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic

/-! Surjectivity of the actual categorical differential map in a commuting
ring square. This is the missing narrow input for the original global
closed-immersion cotangent projection, with the original ring maps retained. -/

noncomputable section
open CategoryTheory
namespace ArithCoh.Archimedean
universe u

theorem commRingKaehlerMap_surjective
    {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : A ⟶ A'} {g' : B ⟶ B'} (fac : g ≫ f' = f ≫ g')
    (hg' : Function.Surjective g') :
    Function.Surjective (CommRingCat.KaehlerDifferential.map fac) := by
  algebraize [f.hom, f'.hom, g.hom, g'.hom, f'.hom.comp g.hom]
  have := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  change Function.Surjective (_root_.KaehlerDifferential.map A A' B B')
  exact _root_.KaehlerDifferential.map_surjective_of_surjective A A' B B' hg'

end ArithCoh.Archimedean
