import GateBOriginalCompletedCoverEtale
import Iut.Anabelian.Genuine.Homs

/-! Realize the ORIGINAL model cover by its actual finite étale affine
orbicurve morphism, before normalizing its local source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalLocalCover
open Iut.Anabelian AffOrbicurve

/-- Realization of the supplied cover, retaining its actual level, subgroup,
isogeny degree and signs. -/
def realizeCover {k : Type u} [Field k] [CharZero k]
    {X Y : Orbicurve k} (c : Orbicurve.Cover X Y) :
    Hom (Genuine.realize X.E X.level X.M X.pm)
      (Genuine.realize Y.E Y.level Y.M Y.pm) := by
  classical
  cases X with | @mk E hE l M pm =>
  cases Y with | @mk E' hE' l' M' pm' =>
  have he : E = E' := c.E_eq
  subst E'
  have hm : ∀ P ∈ M, c.n • P ∈ M' := by
    simpa only [Orbicurve.transportM] using c.M_le
  cases pm <;> cases pm'
  · exact Genuine.realizeHomFF E c.n_pos c.mul hm
  · exact Genuine.realizeHomFT E c.n_pos c.mul hm
  · exact False.elim (Bool.false_ne_true (c.pm_le rfl))
  · exact Genuine.realizeHomTT E c.n_pos c.mul hm

open NumberField ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization
variable (h27 : CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : FinitePlace (WholeField D))
include h27

/-- The exact original underlined local source-to-core cover. -/
def originalLocalCover : Orbicurve.Cover (localCurve h27 D w) (originalLocalCore D w) :=
  (D.orb.XKu_to_CKu.comp D.orb.CKu_to_CK).baseChange
    (FinitePlace.embedding (D.V.sectFin w).maximalIdeal)

/-- Its genuine finite étale affine realization. -/
def originalLocalHom :
    Hom (Genuine.realize (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm)
      (GateBCoreMultiplicityTransport.LocalizedCore D w) :=
  realizeCover (originalLocalCover h27 D w)

end Iut.SourceFaithful.GateBOriginalLocalCover
#print axioms Iut.SourceFaithful.GateBOriginalLocalCover.originalLocalHom
