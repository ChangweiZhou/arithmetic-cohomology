import ActualOriginalTateChain

/-! The original adjacent root-chain maps agree through the genuine inversion
glue. The proof consumes the canonical gluer condition and removes only its
identity casts; no alternative overlap or transition map is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalNeighborMap

section Generic
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) (hI : I.FG)

/-- The original canonical inversion-glued chart inclusions satisfy the
forward adjacent equation on the literal completed-localization source. -/
theorem original_neighbor (i j : ULift.{u} ℤ) (hij : j.down - i.down = 1) :
    annulusOverlapChart R I q ≫ (tateChainInvFormalGlueData R I q hq hI).ι i =
      (annulusChartTransitionInvSpf R I q hI).hom ≫
        annulusOverlapChartY R I q ≫ (tateChainInvFormalGlueData R I q hq hI).ι j := by
  have hne : i ≠ j := by intro h; subst j; simp at hij
  have key := CategoryTheory.GlueData.ofGlueData'_ι_comp
    (tateChainInvGlueData' R I q hq hI) i j hne
  change tateF R I q i j ≫ (tateChainInvFormalGlueData R I q hq hI).ι i =
    tateTInv R I q hI i j ≫ tateF R I q j i ≫
      (tateChainInvFormalGlueData R I q hq hI).ι j at key
  rw [tateF_forward R I q hij, tateTInv_forward R I q hI hij,
    tateF_backward R I q (show i.down - j.down = -1 by omega)] at key
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at key
  exact (cancel_epi (eqToHom (tateV_forward R I q hij))).mp key
end Generic

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The exact neighboring chart equation on the original prescribed root chain. -/
theorem rootChart_neighbor (i j : ULift.{u} ℤ) (hij : j.down - i.down = 1) :
    annulusOverlapChart (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) ≫
        rootChart D w htwo hw i =
      (annulusChartTransitionInvSpf (Integers D w) (maximalIdeal D w)
        (parameter D w htwo hw) (maximalIdeal_fg D w)).hom ≫
      annulusOverlapChartY (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) ≫
        rootChart D w htwo hw j :=
  original_neighbor (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) (maximalIdeal_fg D w) i j hij

end Iut.SourceFaithful.GateAOriginalNeighborMap
#print axioms Iut.SourceFaithful.GateAOriginalNeighborMap.original_neighbor
#print axioms Iut.SourceFaithful.GateAOriginalNeighborMap.rootChart_neighbor
