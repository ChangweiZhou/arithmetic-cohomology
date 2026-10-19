import ActualInitialThetaNativeProfileInd1

/-!
# ONE original root environment still retains the ENTIRE native value profile

IUTII Remark2.5.1(i),(iii), Cor3.5(ii). The source full mu_(2ell)
branches absorb a change between ANY actual original q roots. This is an
exact reparameterization of the WHOLE branch family, BEFORE additive Ind2;
no root orbit is discarded, no field-unit action is commuted through Ind2,
and no root is identified with its conjugacy orbit as a singleton.
It permits the same earlier-source environment/root to parameterize all
arithmetic value profiles. Canonical eta/path existence and all-log/E1/E2
are not asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit
open NumberField Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaNativeValueProfile
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D)

/-- Actual root changes give actual mu_(2ell), with no forgotten marking. -/
def rootRatio (r r0 : RootChoices D p htwo) (w : ModFiber D p) :
    rootsOfUnity (2 * D.ℓ) (completionAt D.Kt (D.V.sectFin w.val)) :=
  ⟨(r w).val / (r0 w).val,by
    rw [mem_rootsOfUnity,div_pow,(r w).property,(r0 w).property,div_self']⟩

/-- ONE fixed original root keeps every branch, by literal native multiplication. -/
def rebaseBranches (r r0 : RootChoices D p htwo) (b : BranchChoices D p) :
    BranchChoices D p := fun i w => b i w * rootRatio D p htwo r r0 w ^ ((i.val+1)^2)

/-- Reparameterization is exact at the ORIGINAL completion coefficient. -/
theorem profileCoefficient_rebase (r r0 : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) (w : ModFiber D p) :
    profileCoefficient D p htwo r0 (rebaseBranches D p htwo r r0 b) i w =
      profileCoefficient D p htwo r b i w := by
  change ((b i w).val * ((r w).val / (r0 w).val)^((i.val+1)^2)) *
    (r0 w).val^((i.val+1)^2) = (b i w).val * (r w).val^((i.val+1)^2)
  rw [div_pow,mul_assoc,div_mul_cancel]

/-- The SAME root/branch choice is shared across EVERY original tensor summand. -/
theorem profileSection_rebase (r r0 : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) :
    profileSection D p htwo r0 (rebaseBranches D p htwo r r0 b) i =
      profileSection D p htwo r b i := by
  funext t
  unfold profileSection
  rw [profileCoefficient_rebase]

/-- A fixed source root environment parameterizes EXACTLY the same WHOLE
actual correlated native branch/shell/Ind2 region, not just a smaller subfamily. -/
theorem correlatedRegion_eq_fixedRoot
    (logs : ∀ q : Nat.Primes, ActualTautologicalLogFrobenioid.NativeLogarithm q)
    (r0 : RootChoices D p htwo) (i : GaussianLabel D) :
    ActualInitialThetaNativeProfileInd1.correlatedRegion D logs p htwo i =
      {x | ∃ b : BranchChoices D p, ∃ e : Isometries D p (logs p) i,
        ∃ z : Packet D p i, z ∈ shell D p (logs p) i ∧
          x = ActualInitialThetaSourcePacket.action D p (logs p) i e
            (profileSection D p htwo r0 b i * z)} := by
  ext x
  constructor
  · rintro ⟨r,b,e,z,hz,rfl⟩
    refine ⟨rebaseBranches D p htwo r r0 b,e,z,hz,?_⟩
    rw [profileSection_rebase]
  · rintro ⟨b,e,z,hz,rfl⟩
    exact ⟨r0,b,e,z,hz,rfl⟩

end Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit.rootRatio
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit.rebaseBranches
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit.profileCoefficient_rebase
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit.profileSection_rebase
#print axioms Iut.SourceFaithful.ActualOriginalThetaSourceRootOrbit.correlatedRegion_eq_fixedRoot
