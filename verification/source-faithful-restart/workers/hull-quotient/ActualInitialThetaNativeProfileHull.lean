import ActualInitialThetaNativeValueProfile
import ActualInitialThetaGaussianHull

/-!
# Actual full native branch profile -> least hull -> relative determinant

This extends the native Gaussian/Ind2 ARITHMETIC portion
with every source mu_(2ell) sign/root branch BEFORE applying additive Ind2.
Each original tensor tuple, literal native source shell, full additive Ism
family, actual least principal holomorphic hull, selected-zero relative
normalized determinant, and full Galois/cQ3 cover functor are retained.
There is no source eta witness, all-log/Ind3 identification, Theta-link,
or final E1/E2 comparison in the hypotheses or conclusions.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaNativeProfileHull
open NumberField CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaNativeValueProfile
open ActualSourceInd2TensorAction ActualGaussianRootOrbitTopology
open ActualGaussianInd2Hull ActualSourceLogShellTopology ActualSourceTensorHull
open scoped Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (t : SourceTuple D p i)

/-- The genuine selected completion in this ORIGINAL tensor tuple. -/
abbrev CoefficientField := completionAt D.Kt
  (finPart D.Kt (places D p i t (distinguished D i)))

/-- Actual 2ell-th-root branch group, without quotienting or selecting a root. -/
abbrev Branch := rootsOfUnity (2*D.ℓ) (CoefficientField D p i t)

/-- Actual unit coefficient: a native branch times the original j-squared q power. -/
def coefficientUnit
    (z : rootFiber D htwo (finPart D.Kt (places D p i t (distinguished D i))))
    (b : Branch D p i t) : (Tensor D.Kt (.finite p) (places D p i t))ˣ :=
  Units.map (incl p (places D p i t) (distinguished D i)
    (finPart D.Kt (places D p i t (distinguished D i)))
    (by obtain ⟨w,hw,_⟩ := (placesOver D p i t (distinguished D i)).out
        simp only [hw,finPart_finite])).toMonoidHom
    (b.val * z.val^((i.val+1)^2))

/-- The WHOLE actual native coefficient orbit, retaining all branches and roots. -/
def coefficientOrbit : Set (Tensor D.Kt (.finite p) (places D p i t)) :=
  Set.range fun a : rootFiber D htwo
      (finPart D.Kt (places D p i t (distinguished D i))) × Branch D p i t =>
    (coefficientUnit D p htwo i t a.1 a.2 : Tensor D.Kt (.finite p) (places D p i t))

/-- The correlated ORIGINAL packet coefficient lands in this SAME literal orbit. -/
theorem profileSection_mem_coefficientOrbit
    (r : RootChoices D p htwo) (b : BranchChoices D p) :
    profileSection D p htwo r b i t ∈ coefficientOrbit D p htwo i t := by
  refine ⟨(r (t (distinguished D i)),b i (t (distinguished D i))),?_⟩
  rfl

/-- Finiteness is a genuine root-polynomial consequence, not a finite Ism assumption. -/
theorem coefficientOrbit_finite : (coefficientOrbit D p htwo i t).Finite := by
  classical
  letI : NeZero (2*D.ℓ) := ⟨by have h := D.prime.five_le; change 2*D.prime.ℓ ≠ 0; omega⟩
  letI := (rootFiber_finite D htwo
    (finPart D.Kt (places D p i t (distinguished D i)))).fintype
  exact Set.finite_range _

/-- Literal native source-shell translates by every original branch coefficient. -/
def nativeRegion : Set (Tensor D.Kt (.finite p) (places D p i t)) :=
  ⋃ a ∈ coefficientOrbit D p htwo i t,
    a • (sourceTensorShell p L (places D p i t) : Set (Tensor D.Kt (.finite p) (places D p i t)))

/-- The exact source region is compact before Ind2. -/
theorem nativeRegion_isCompact : IsCompact (nativeRegion D p L htwo i t) :=
  (coefficientOrbit_finite D p htwo i t).isCompact_biUnion fun a _ =>
    isCompact_smul a (sourceTensorShell_isCompact p L (places D p i t))

/-- Every source coefficient is an actual tensor unit, so the native region is open. -/
theorem nativeRegion_isOpen : IsOpen (nativeRegion D p L htwo i t) := by
  apply isOpen_biUnion
  rintro a ⟨⟨z,b⟩,rfl⟩
  exact isOpen_smul_of_isUnit (coefficientUnit D p htwo i t z b).isUnit
    (sourceTensorShell_isOpen p L (places D p i t))

/-- Nonemptiness uses an actual original q root and the literal source shell's zero. -/
theorem nativeRegion_nonempty : (nativeRegion D p L htwo i t).Nonempty := by
  let z : rootFiber D htwo (finPart D.Kt (places D p i t (distinguished D i))) :=
    ⟨qrootUnit D htwo _,qroot_mem_rootFiber D htwo _⟩
  refine ⟨0,Set.mem_iUnion₂.mpr ⟨_,⟨(z,1),rfl⟩,?_⟩⟩
  exact ⟨0,(sourceTensorShell p L (places D p i t)).zero_mem,smul_zero _⟩

/-- ALL additive Ind2 maps are applied after the actual native branch family is formed. -/
def region : Set (Tensor D.Kt (.finite p) (places D p i t)) :=
  ind2Images p L (places D p i t) (nativeRegion D p L htwo i t)

/-- Actual profile coefficients multiplying the native shell reach the derived Ind2 region.
This uses the original ordered operations; it never commutes Ind2 with multiplication. -/
theorem profile_shell_ind2_mem
    (r : RootChoices D p htwo) (b : BranchChoices D p)
    (e : TensorIsm p L (places D p i t))
    (x : Tensor D.Kt (.finite p) (places D p i t))
    (hx : x ∈ sourceTensorShell p L (places D p i t)) :
    tensorAction p L (places D p i t) e
      (@SMul.smul (Tensor D.Kt (.finite p) (places D p i t))
        (Tensor D.Kt (.finite p) (places D p i t)) inferInstance
        (profileSection D p htwo r b i t) x) ∈
      region D p L htwo i t := by
  refine Set.mem_iUnion.mpr ⟨e,?_⟩
  refine ⟨_,Set.mem_iUnion₂.mpr ⟨_,profileSection_mem_coefficientOrbit D p htwo i t r b,?_⟩,rfl⟩
  exact ⟨x,hx,rfl⟩

/-- Positive finite-volume admissibility is PROVED for this original arithmetic family. -/
theorem region_admissible : region D p L htwo i t ∈ admissible (.finite p) (places D p i t) :=
  ind2Images_admissible p L (places D p i t)
    (nativeRegion_isCompact D p L htwo i t) (nativeRegion_isOpen D p L htwo i t)
    (nativeRegion_nonempty D p L htwo i t)

/-- The actual least principal holomorphic hull exists; it is not an assigned bound. -/
theorem region_hull_exists :
    ∃ a : (Tensor D.Kt (.finite p) (places D p i t))ˣ,
      region D p L htwo i t ⊆ (a : Tensor D.Kt (.finite p) (places D p i t))
      • integral p (places D p i t) ∧
      ∀ b : (Tensor D.Kt (.finite p) (places D p i t))ˣ,
        region D p L htwo i t ⊆ (b : Tensor D.Kt (.finite p) (places D p i t))
      • integral p (places D p i t) →
        (a : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) ⊆
          (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) := by
  obtain ⟨a,ha,hsub,hleast⟩ := exists_leastHull_finite p (places D p i t)
    (region_admissible D p L htwo i t)
  obtain ⟨a,rfl⟩ := ha
  exact ⟨a,hsub,fun b hb => hleast b b.isUnit hb⟩

/-- A genuine unit generator of the derived least hull. -/
def hullUnit : (Tensor D.Kt (.finite p) (places D p i t))ˣ :=
  Classical.choose (region_hull_exists D p L htwo i t)

/-- Native branch/Ind2 outputs lie in the derived arithmetic hull. -/
theorem region_subset_hull : region D p L htwo i t ⊆
    (hullUnit D p L htwo i t : Tensor D.Kt (.finite p) (places D p i t))
      • integral p (places D p i t) :=
  (Classical.choose_spec (region_hull_exists D p L htwo i t)).1

/-- Leastness is retained for the SAME actual hull. -/
theorem hull_least (b : (Tensor D.Kt (.finite p) (places D p i t))ˣ)
    (hb : region D p L htwo i t ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t)) :
    (hullUnit D p L htwo i t : Tensor D.Kt (.finite p) (places D p i t))
      • integral p (places D p i t) ⊆
      (b : Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) :=
  (Classical.choose_spec (region_hull_exists D p L htwo i t)).2 b hb

/-- Actual selected-zero relative normalized determinant of this derived source hull. -/
def determinantObject :=
  ActualHullFrobenioidObject.determinantObject p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D p L htwo i t)

/-- All original selected-zero Galois covers and structure-poly-morphism orbits remain. -/
def cQ3CoverFunctor :=
  ActualHullFrobenioidObject.cQ3CoverFunctor p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D p L htwo i t)

instance cQ3CoverFunctor_faithful : (cQ3CoverFunctor D p L htwo i t).Faithful :=
  ActualHullFrobenioidObject.cQ3CoverFunctor_faithful p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D p L htwo i t)

end Iut.SourceFaithful.ActualInitialThetaNativeProfileHull

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.CoefficientField
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.Branch
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.coefficientUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.coefficientOrbit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.profileSection_mem_coefficientOrbit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.coefficientOrbit_finite
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.nativeRegion
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.nativeRegion_isCompact
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.nativeRegion_isOpen
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.nativeRegion_nonempty
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.region
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.profile_shell_ind2_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.region_admissible
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.region_hull_exists
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.hullUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.region_subset_hull
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.hull_least
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.determinantObject
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.cQ3CoverFunctor
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileHull.cQ3CoverFunctor_faithful
