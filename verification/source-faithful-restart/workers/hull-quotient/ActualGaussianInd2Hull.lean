import ActualGaussianRootOrbitTopology
import ActualSourceTensorHull

/-!
# Actual native Gaussian action and ALL source Ind2 images have genuine hulls

III3.5(ii)(c), III3.11(i)(a),(b),(Ind2), III Remark3.9.5(i).
We apply the ORIGINAL initial-Theta Gaussian root orbit multiplicatively
to its literal native source tensor shell, then apply ALL additive source
factor isometries. No field-automorphism restriction or maximal-order
replacement is used. Boundedness is DERIVED from the compact open native
shell fixed by those maps, not supplied as an assumption on this family.

These are the actual native Gaussian/Ind2 arithmetic operations only.
The WHOLE U of3.12 also requires the original Kummer/Ind1 processions and
noninvertible Ind3 transitions. Equality with that wholeU is not asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualGaussianInd2Hull

open NumberField MeasureTheory Module Filter Topology Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualSourceInd2TensorAction ActualSourceTensorHull
open ActualSourceLogShellTopology ActualInitialThetaGaussianPilot ActualGaussianRootOrbitTopology
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)
variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ j, Fact (IsOver F p (c j))]

/-- The prescribed actual Ind2 operation on this original completion tensor packet. -/
def ind2Images (U : Set (Tensor F (.finite p) c)) : Set (Tensor F (.finite p) c) :=
  ⋃ e : TensorIsm p L c, tensorAction p L c e '' U

/-- Every bounded arithmetic region fits in a scalar multiple of the native source shell. -/
theorem exists_scale_into_source {U : Set (Tensor F (.finite p) c)} (hU : Bornology.IsBounded U) :
    ∃ a : ℚ_[p], a ≠ 0 ∧ a • U ⊆ sourceTensorShell p L c := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (sourceTensorShell_mem_nhds p L c)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (max R 0 + 1) by positivity)
    (Padic.norm_p_lt_one (p := (p : ℕ)))
  refine ⟨(p : ℚ_[p]) ^ n, pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow]
  have hxR : ‖x‖ < max R 0 + 1 := (hR x hx).trans_lt (by have := le_max_left R 0; linarith)
  calc ‖(p : ℚ_[p])‖ ^ n * ‖x‖
      ≤ ‖(p : ℚ_[p])‖ ^ n * (max R 0 + 1) := mul_le_mul_of_nonneg_left hxR.le (by positivity)
    _ < ε := (lt_div_iff₀ (by positivity)).mp hn

/-- Uniform boundedness for ALL actual source Ind2 maps, from their true stable lattice. -/
theorem ind2Images_isBounded {U : Set (Tensor F (.finite p) c)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (ind2Images p L c U) := by
  obtain ⟨a, ha, hsub⟩ := exists_scale_into_source p L c hU
  have hbound := ((sourceTensorShell_isCompact p L c).image (continuous_const_smul a⁻¹)).isBounded
  apply hbound.subset
  rintro y hy
  obtain ⟨e, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨tensorAction p L c e (a • x), tensorAction_shell p L c e ⟨a • x, hsub ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
  rw [map_smul]
  change a⁻¹ • (a • tensorAction p L c e x) = tensorAction p L c e x
  exact inv_smul_smul₀ ha _

/-- Actual linear Ind2 maps send open regions to open regions. -/
theorem ind2Images_isOpen {U : Set (Tensor F (.finite p) c)} (hU : IsOpen U) :
    IsOpen (ind2Images p L c U) :=
  isOpen_iUnion fun e => (tensorAction p L c e).toContinuousLinearEquiv.toHomeomorph.isOpenMap U hU

/-- No finite-image assumption on Ism is used to obtain positive finite-volume admissibility. -/
theorem ind2Images_admissible {U : Set (Tensor F (.finite p) c)}
    (hUc : IsCompact U) (hUo : IsOpen U) (hUne : U.Nonempty) :
    ind2Images p L c U ∈ admissible (.finite p) c := by
  have ho := ind2Images_isOpen p L c hUo
  have hb := ind2Images_isBounded p L c hUc.isBounded
  have hn : (ind2Images p L c U).Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨tensorAction p L c (fun _ => 1) x, Set.mem_iUnion.mpr ⟨_, ⟨x, hx, rfl⟩⟩⟩
  exact ⟨hn, hb.isCompact_closure, ho.measurableSet, ho.measure_pos _ hn, hb.measure_lt_top⟩

section Gaussian
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (i : GaussianLabel D)
variable (d : ActualInitialThetaGaussianPilot.Capsule D i → Place D.Kt)
variable [hd : ∀ j, Fact (IsOver D.Kt p (d j))]

/-- Original Gaussian roots act on the LITERAL native tensor shell; retain ALL roots. -/
def nativeGaussianRegion : Set (Tensor D.Kt (.finite p) d) :=
  ⋃ a ∈ gaussianRootOrbit D htwo p i d,
    a • (sourceTensorShell p L d : Set (Tensor D.Kt (.finite p) d))

/-- The true arithmetic root orbit is finite and the true source shell is compact. -/
theorem nativeGaussianRegion_isCompact : IsCompact (nativeGaussianRegion p L D htwo i d) :=
  (gaussianRootOrbit_finite D htwo p i d).isCompact_biUnion fun a _ =>
    isCompact_smul a (sourceTensorShell_isCompact p L d)

/-- Each actual Gaussian coefficient is a unit of the original tensor algebra. -/
theorem nativeGaussianRegion_isOpen : IsOpen (nativeGaussianRegion p L D htwo i d) := by
  apply isOpen_biUnion
  rintro a ⟨z, hz, rfl⟩
  exact isOpen_smul_of_isUnit (show IsUnit (gaussianValue D p i d z) from
    ⟨gaussianUnit D p i d z, rfl⟩) (sourceTensorShell_isOpen p L d)

/-- Zero belongs to a genuine Gaussian translate of the source integral structure. -/
theorem nativeGaussianRegion_nonempty : (nativeGaussianRegion p L D htwo i d).Nonempty := by
  let z := qrootUnit D htwo (finPart D.Kt (d (distinguished D i)))
  refine ⟨0, Set.mem_iUnion₂.mpr ⟨gaussianValue D p i d z, chosen_gaussian_mem D htwo p i d, ?_⟩⟩
  exact ⟨0, (sourceTensorShell p L d).zero_mem, smul_zero _⟩

/-- ALL actual native Gaussian/Ind2 images have proved finite positive-volume admissibility. -/
theorem gaussianInd2_admissible :
    ind2Images p L d (nativeGaussianRegion p L D htwo i d) ∈ admissible (.finite p) d :=
  ind2Images_admissible p L d (nativeGaussianRegion_isCompact p L D htwo i d)
    (nativeGaussianRegion_isOpen p L D htwo i d) (nativeGaussianRegion_nonempty p L D htwo i d)

/-- Genuine least hull of that original arithmetic Gaussian/Ind2 family. -/
theorem gaussianInd2_exists_leastHull :
    ∃ a : Tensor D.Kt (.finite p) d, IsUnit a ∧
      ind2Images p L d (nativeGaussianRegion p L D htwo i d) ⊆ a • integral p d ∧
      ∀ b : Tensor D.Kt (.finite p) d, IsUnit b →
        ind2Images p L d (nativeGaussianRegion p L D htwo i d) ⊆ b • integral p d →
        a • integral p d ⊆ b • integral p d :=
  exists_leastHull_finite p d (gaussianInd2_admissible p L D htwo i d)

end Gaussian
end Iut.SourceFaithful.ActualGaussianInd2Hull

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.ind2Images
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.exists_scale_into_source
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.ind2Images_isBounded
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.ind2Images_isOpen
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.ind2Images_admissible
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.nativeGaussianRegion
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.nativeGaussianRegion_isCompact
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.nativeGaussianRegion_isOpen
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.nativeGaussianRegion_nonempty
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.gaussianInd2_admissible
#print axioms Iut.SourceFaithful.ActualGaussianInd2Hull.gaussianInd2_exists_leastHull
