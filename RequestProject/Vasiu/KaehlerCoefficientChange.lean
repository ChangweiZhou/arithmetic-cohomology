import Mathlib.RingTheory.Unramified.Basic

/-! # Changing a formally unramified coefficient ring

In a tower `R → B → C`, if `B/R` is formally unramified, the canonical
map `Ω[C⁄R] → Ω[C⁄B]` is a `C`-linear equivalence. It preserves the
differential of every element of `C`.

The proof uses the existing transitivity exact sequence. Its first term
`C ⊗[B] Ω[B⁄R]` vanishes, while the final differential map is surjective.
-/

noncomputable section

namespace VasiuICM

universe u v w

variable (R : Type u) (B : Type v) (C : Type w)
  [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  [hBR : Algebra.FormallyUnramified R B]

include hBR

/-- The canonical coefficient-change map is bijective when the intervening
coefficient algebra is formally unramified. -/
theorem kaehlerCoefficientChange_bijective :
    Function.Bijective (KaehlerDifferential.map R B C C) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange R B C]
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  · exact KaehlerDifferential.map_surjective R B C

/-- The canonical equivalence obtained by changing from `R` to the formally
unramified coefficient algebra `B`, without changing `C`. -/
def kaehlerCoefficientChangeEquiv : Ω[C⁄R] ≃ₗ[C] Ω[C⁄B] :=
  LinearEquiv.ofBijective (KaehlerDifferential.map R B C C)
    (kaehlerCoefficientChange_bijective R B C)

@[simp]
theorem kaehlerCoefficientChangeEquiv_D (c : C) :
    kaehlerCoefficientChangeEquiv R B C (KaehlerDifferential.D R C c) =
      KaehlerDifferential.D B C c := by
  exact KaehlerDifferential.map_D R B C C c

@[simp]
theorem kaehlerCoefficientChangeEquiv_symm_D (c : C) :
    (kaehlerCoefficientChangeEquiv R B C).symm (KaehlerDifferential.D B C c) =
      KaehlerDifferential.D R C c := by
  apply (kaehlerCoefficientChangeEquiv R B C).injective
  rw [LinearEquiv.apply_symm_apply, kaehlerCoefficientChangeEquiv_D]

end VasiuICM

#print axioms VasiuICM.kaehlerCoefficientChange_bijective
#print axioms VasiuICM.kaehlerCoefficientChangeEquiv
#print axioms VasiuICM.kaehlerCoefficientChangeEquiv_D
