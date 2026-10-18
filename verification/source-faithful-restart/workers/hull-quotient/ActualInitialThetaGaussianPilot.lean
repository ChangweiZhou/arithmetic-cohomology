import ActualSourceInd2TensorAction
import Iut.Concrete.ThetaLocalConstruct.Data

/-!
# Actual initial-Theta Gaussian values with the WHOLE root orbit

IUT I Example3.2(iv); III3.4(ii), III3.5(ii)(c), III Definition3.8(i).
The source splitting monoid has Gaussian values q_underlined^(j^2), where
q_underlined^(2ell) is the actual Tate parameter. This file constructs those
values in the ORIGINAL chosen tensor completions from actual InitialThetaData.
Every 2ell-th-root choice is retained, rather than replacing the full orbit
by cancellation of one chosen root.

The import of ThetaLocalConstruct.Data is used ONLY for its proved Tate-root
construction qrootOf and qrootOf_spec. No ThetaRegion/thetaFinite owner-defined
IUT IV container or LocalTheory.indAut is used. These are arithmetic VALUES
and their genuine Ind2 images. They are not asserted to be the whole source
Theta region U: full Kummer/Ind1/noninvertible Ind3 still have to be built.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaGaussianPilot

open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualSourceInd2TensorAction

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (p : Nat.Primes) (L : NativeLogarithm p)

/-- The genuine positive Gaussian labels j=1,...,(ell-1)/2. -/
abbrev GaussianLabel := Fin ((D.ℓ - 1) / 2)

/-- The source capsule S_(j+1) has the labels0,...,j. -/
abbrev Capsule (i : GaussianLabel D) := Fin (i.val + 2)

/-- Original j-th distinguished factor in that capsule. -/
def distinguished (i : GaussianLabel D) : Capsule D i := Fin.last (i.val + 1)

/-- The checked 2ell-th root constructed from the ORIGINAL Tate uniformization. -/
def qrootUnit (w : FinitePlace D.Kt) : (completionAt D.Kt w)ˣ :=
  Units.mk0 (Iut.qrootOf D htwo w) (Iut.qrootOf_ne_zero D htwo w)

/-- Keep EVERY root choice with the same actual Tate-parameter power. -/
def rootFiber (w : FinitePlace D.Kt) : Set (completionAt D.Kt w)ˣ :=
  {z | z ^ (2 * D.ℓ) = qrootUnit D htwo w ^ (2 * D.ℓ)}

@[simp] theorem qroot_mem_rootFiber (w : FinitePlace D.Kt) :
    qrootUnit D htwo w ∈ rootFiber D htwo w := rfl

/-- At every actual bad place this is the source's Tate parameter, not a free scalar. -/
theorem rootFiber_tate {w : FinitePlace D.Kt} (hw : Iut.IsBadK D w)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    (z : completionAt D.Kt w) ^ (2 * D.ℓ) = ((D.tate.S w hw).t.q : Iut.localCompletion w) := by
  have h := congrArg (fun z : (completionAt D.Kt w)ˣ => (z : completionAt D.Kt w)) hz
  exact h.trans (Iut.qrootOf_spec D htwo hw)

/-- Different genuine root choices differ by an ACTUAL 2ell-th root of unity. -/
theorem rootFiber_twist_pow (w : FinitePlace D.Kt)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    (z / qrootUnit D htwo w) ^ (2 * D.ℓ) = 1 := by
  rw [div_pow, hz, div_self']

section Packet
variable (i : GaussianLabel D) (c : Capsule D i → Place D.Kt)
variable [hc : ∀ a, Fact (IsOver D.Kt p (c a))]

/-- The ACTUAL Gaussian value in the distinguished tensor factor. -/
def gaussianValue (z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ) :
    Tensor D.Kt (.finite p) c :=
  incl p c (distinguished D i) (finPart D.Kt (c (distinguished D i)))
    (by
      obtain ⟨w, hw, _⟩ := (hc (distinguished D i)).out
      simp only [hw, finPart_finite])
    ((z : completionAt D.Kt _) ^ ((i.val + 1) ^ 2))

/-- The original Gaussian coefficient is a true unit of the ACTUAL tensor algebra. -/
def gaussianUnit (z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ) :
    (Tensor D.Kt (.finite p) c)ˣ :=
  Units.map (incl p c (distinguished D i) (finPart D.Kt (c (distinguished D i)))
    (by
      obtain ⟨w, hw, _⟩ := (hc (distinguished D i)).out
      simp only [hw, finPart_finite])).toMonoidHom (z ^ ((i.val + 1) ^ 2))

@[simp] theorem gaussianUnit_val
    (z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ) :
    (gaussianUnit D p i c z : Tensor D.Kt (.finite p) c) = gaussianValue D p i c z := rfl

/-- Full root choices stay visible as actual torsion twists in the tensor algebra. -/
theorem gaussianUnit_root_twist_pow
    {z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ}
    (hz : z ∈ rootFiber D htwo _) :
    (gaussianUnit D p i c z /
      gaussianUnit D p i c (qrootUnit D htwo _)) ^ (2 * D.ℓ) = 1 := by
  unfold gaussianUnit
  rw [← map_div, ← div_pow, ← map_pow]
  have h := rootFiber_twist_pow D htwo _ hz
  rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow, map_one]

/-- Its full source root-of-unity orbit is kept BEFORE any isometry/degree. -/
def gaussianRootOrbit : Set (Tensor D.Kt (.finite p) c) :=
  gaussianValue D p i c '' rootFiber D htwo (finPart D.Kt (c (distinguished D i)))

/-- The source-chosen root supplies one member, without discarding the others. -/
theorem chosen_gaussian_mem :
    gaussianValue D p i c (qrootUnit D htwo (finPart D.Kt (c (distinguished D i)))) ∈
      gaussianRootOrbit D htwo p i c :=
  ⟨_, qroot_mem_rootFiber D htwo _, rfl⟩

/-- Apply ALL actual source additive factor isometries to the actual root orbit. -/
def gaussianInd2Images : Set (Tensor D.Kt (.finite p) c) :=
  ⋃ e : TensorIsm p L c, tensorAction p L c e '' gaussianRootOrbit D htwo p i c

/-- This records exactly an Ind2 image of an ORIGINAL arithmetic Gaussian value. -/
theorem gaussian_image_mem (e : TensorIsm p L c)
    {z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ}
    (hz : z ∈ rootFiber D htwo _) :
    tensorAction p L c e (gaussianValue D p i c z) ∈ gaussianInd2Images D htwo p L i c :=
  Set.mem_iUnion.mpr ⟨e, ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩

end Packet
end Iut.SourceFaithful.ActualInitialThetaGaussianPilot

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.GaussianLabel
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.Capsule
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.distinguished
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.qrootUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.rootFiber
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.qroot_mem_rootFiber
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.rootFiber_tate
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.rootFiber_twist_pow
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianValue
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianUnit_val
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianUnit_root_twist_pow
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianRootOrbit
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.chosen_gaussian_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussianInd2Images
#print axioms Iut.SourceFaithful.ActualInitialThetaGaussianPilot.gaussian_image_mem
