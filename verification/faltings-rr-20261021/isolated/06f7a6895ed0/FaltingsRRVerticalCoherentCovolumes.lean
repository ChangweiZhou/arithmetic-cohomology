import FaltingsRRVerticalActualMixedIndices
import FaltingsRRVerticalCardLog
import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import Mathlib.Algebra.Module.ZLattice.Covolume
import Lean.Util.CollectAxioms

/-! RR-local actual upper-coordinate covolume application. SOURCE ONLY.
The lower lattices are the images of the ORIGINAL vertical row maps in the
upper mixed realizations. Their fullness is derived from the checked finite
indices. No chosen lattice, Haar ratio, determinant isometry, or chi increment
is a premise. Comparison with lower independent coordinates remains separate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open scoped Classical
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
local macro "vmixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "vindex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "vlog%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCardLog
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "vcoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "vdensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "vdiscrete%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarDiscrete
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => (vmixed% verticalUpper) C hregular hdim x v hx N hN
local notation "hM" => (vmixed% verticalUpper_line) C hregular hdim x v hx N hN
local notation "j0" => (vmixed% verticalActualMixed0) C hregular hdim x v hx N hN
local notation "j1" => (vmixed% verticalActualMixedFree1) C hregular hdim x v hx N hN
local notation "f0" => (vindex% verticalF) C hregular hdim x v hx N hN 0
local notation "ff" => (vindex% verticalFreeMap) C hregular hdim x v hx N hN
local notation "I0" => (vindex% verticalIndex0) C hregular hdim x v hx N hN
local notation "I1" => (vindex% verticalIndex1) C hregular hdim x v hx N hN
local notation "TA" => (vindex% verticalTorA) C hregular hdim x v hx N hN
local notation "TB" => (vindex% verticalTorB) C hregular hdim x v hx N hN
local notation "Q" q:arg => (vindex% verticalQ) C hregular hdim x v hx N hN q
private abbrev verticalCoherentUpper0 := LinearMap.range j0
private abbrev verticalCoherentLower0 := LinearMap.range ((j0).comp ((f0).restrictScalars ℤ))
private abbrev verticalCoherentUpper1 := LinearMap.range j1
private abbrev verticalCoherentLower1 := LinearMap.range ((j1).comp ((ff).restrictScalars ℤ))
local notation "U0" => verticalCoherentUpper0 C hregular hdim x v hx N hN
local notation "L0" => verticalCoherentLower0 C hregular hdim x v hx N hN
local notation "U1" => verticalCoherentUpper1 C hregular hdim x v hx N hN
local notation "L1" => verticalCoherentLower1 C hregular hdim x v hx N hN

private instance verticalCoherentBorel (q : ℕ) :
    BorelSpace (originalHRMixedSpace C M q) := by
  exact @Pi.borelSpace (Fin (originalHRRank C M q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)

private abbrev verticalCoherentVolume (q : ℕ) :
    Measure (originalHRMixedSpace C M q) :=
  (volume : Measure (Fin (originalHRRank C M q) → mixedEmbedding.mixedSpace K))
local notation "μ0" => verticalCoherentVolume C hregular hdim x v hx N hN 0
local notation "μ1" => verticalCoherentVolume C hregular hdim x v hx N hN 1

private instance verticalCoherentPlainHaar (q : ℕ) :
    Measure.IsAddHaarMeasure (verticalCoherentVolume C hregular hdim x v hx N hN q) := by
  exact @Measure.pi.isAddHaarMeasure (Fin (originalHRRank C M q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private theorem verticalCoherentUpper1_eq :
    U1 = (vcoordinates% originalHRMixedLattice) C M hM 1 := by
  let T := Submodule.torsion (𝓞 K) (HR (baseHom C.f) M 1)
  let j := (vcoordinates% originalHRMixedMap) C M hM 1
  let h : T.restrictScalars ℤ ≤ LinearMap.ker j :=
    ((vdiscrete% originalHRMixedMap_ker) C M hM 1).symm.le
  change LinearMap.range (((T.restrictScalars ℤ).liftQ j h).comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ T).symm.toLinearMap) = LinearMap.range j
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_liftQ]

private theorem verticalCoherentLower0_le : L0 ≤ U0 := by
  rintro y ⟨a, rfl⟩
  exact ⟨_, rfl⟩
private theorem verticalCoherentIndex0 : (L0).toAddSubgroup.relIndex (U0).toAddSubgroup = I0 :=
  (vindex% vertical_index0_embedded) C hregular hdim x v hx N hN j0
    ((vmixed% verticalActualMixed0_injective) C hregular hdim x v hx N hN)
private instance verticalCoherentUpper0_discrete : DiscreteTopology U0 := by
  exact (vdensity% originalHRMixedLattice_isDiscrete) C M hM 0
private instance verticalCoherentUpper0_lattice : IsZLattice ℝ (E := originalHRMixedSpace C M 0) U0 := by
  exact (vdensity% originalHRMixedLattice_isZLattice) C M hM 0
private instance verticalCoherentLower0_discrete : DiscreteTopology L0 :=
  DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology U0))
    (verticalCoherentLower0_le C hregular hdim x v hx N hN)
private instance verticalCoherentLower0_lattice : IsZLattice ℝ (E := originalHRMixedSpace C M 0) L0 := by
  constructor
  apply top_le_iff.mp
  rw [← IsZLattice.span_top (K := ℝ) (E := originalHRMixedSpace C M 0) (L := U0)]
  apply Submodule.span_le.mpr
  intro y hy
  have hi : (L0).toAddSubgroup.relIndex (U0).toAddSubgroup ≠ 0 := by
    rw [verticalCoherentIndex0]
    exact (vlog% vertical_index0_ne_zero) C hregular hdim x v hx N hN
  obtain ⟨n, hn, _, hny⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hi hy
  have hmem : n • y ∈ Submodule.span ℝ (L0 : Set (originalHRMixedSpace C M 0)) :=
    Submodule.subset_span (R := ℝ)
      (s := (L0 : Set (originalHRMixedSpace C M 0))) hny.1
  have hmem' : (n : ℝ) • y ∈ Submodule.span ℝ
      (L0 : Set (originalHRMixedSpace C M 0)) := by
    simpa only [Nat.cast_smul_eq_nsmul] using hmem
  exact (Submodule.smul_mem_iff
    (Submodule.span ℝ (L0 : Set (originalHRMixedSpace C M 0)))
    (x := y) (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)).mp hmem'

private theorem verticalCoherentCovolume0 :
    ZLattice.covolume (E := originalHRMixedSpace C M 0) L0 μ0 / ZLattice.covolume (E := originalHRMixedSpace C M 0) U0 μ0 = (I0 : ℝ) := by
  classical
  letI : Module.Finite ℤ U0 := ZLattice.module_finite ℝ (E := originalHRMixedSpace C M 0) U0
  letI : Module.Free ℤ U0 := ZLattice.module_free ℝ (E := originalHRMixedSpace C M 0) U0
  letI : Module.Finite ℤ L0 := ZLattice.module_finite ℝ (E := originalHRMixedSpace C M 0) L0
  letI : Module.Free ℤ L0 := ZLattice.module_free ℝ (E := originalHRMixedSpace C M 0) L0
  let bU := Module.Free.chooseBasis ℤ U0
  let bLraw := Module.Free.chooseBasis ℤ L0
  let e := (bLraw.ofZLatticeBasis ℝ L0).indexEquiv (bU.ofZLatticeBasis ℝ U0)
  let bL := bLraw.reindex e
  let b0 := bU.ofZLatticeBasis ℝ U0
  have hU : ZLattice.covolume (E := originalHRMixedSpace C M 0) U0 μ0 = (μ0).real (ZSpan.fundamentalDomain b0) :=
    ZLattice.covolume_eq_measure_fundamentalDomain (E := originalHRMixedSpace C M 0) U0 μ0
      (ZLattice.isAddFundamentalDomain bU μ0)
  have hdet : |b0.det (fun j => (bL j : originalHRMixedSpace C M 0))| =
      ((L0).toAddSubgroup.relIndex (U0).toAddSubgroup : ℝ) := by
    rw [AddSubgroup.relIndex_eq_natAbs_det _ _
      (verticalCoherentLower0_le C hregular hdim x v hx N hN) bL bU,
      Nat.cast_natAbs, Int.cast_abs]
    congr 1
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
    exact bU.ofZLatticeBasis_repr_apply ℝ U0
      ⟨bL j, verticalCoherentLower0_le C hregular hdim x v hx N hN (bL j).property⟩ i
  apply (div_eq_iff (ZLattice.covolume_ne_zero (E := originalHRMixedSpace C M 0) U0 μ0)).mpr
  rw [ZLattice.covolume_eq_det_mul_measureReal (E := originalHRMixedSpace C M 0) L0 μ0 bL b0]
  change |b0.det (fun j => (bL j : originalHRMixedSpace C M 0))| *
    (μ0).real (ZSpan.fundamentalDomain b0) =
      (I0 : ℝ) * ZLattice.covolume (E := originalHRMixedSpace C M 0) U0 μ0
  rw [hdet, verticalCoherentIndex0, ← hU]

private theorem verticalCoherentLower1_le : L1 ≤ U1 := by
  rintro y ⟨a, rfl⟩
  exact ⟨_, rfl⟩
private theorem verticalCoherentIndex1 : (L1).toAddSubgroup.relIndex (U1).toAddSubgroup = I1 :=
  (vindex% vertical_index1_embedded) C hregular hdim x v hx N hN j1
    ((vmixed% verticalActualMixedFree1_injective) C hregular hdim x v hx N hN)
private instance verticalCoherentUpper1_discrete : DiscreteTopology U1 := by
  rw [verticalCoherentUpper1_eq]
  exact (vdensity% originalHRMixedLattice_isDiscrete) C M hM 1
private instance verticalCoherentUpper1_lattice : IsZLattice ℝ (E := originalHRMixedSpace C M 1) U1 := by
  constructor
  rw [verticalCoherentUpper1_eq]
  exact @IsZLattice.span_top ℝ _ (originalHRMixedSpace C M 1) _ _
    ((vcoordinates% originalHRMixedLattice) C M hM 1)
    ((vdensity% originalHRMixedLattice_isDiscrete) C M hM 1)
    ((vdensity% originalHRMixedLattice_isZLattice) C M hM 1)
private instance verticalCoherentLower1_discrete : DiscreteTopology L1 :=
  DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology U1))
    (verticalCoherentLower1_le C hregular hdim x v hx N hN)
private instance verticalCoherentLower1_lattice : IsZLattice ℝ (E := originalHRMixedSpace C M 1) L1 := by
  constructor
  apply top_le_iff.mp
  rw [← IsZLattice.span_top (K := ℝ) (E := originalHRMixedSpace C M 1) (L := U1)]
  apply Submodule.span_le.mpr
  intro y hy
  have hi : (L1).toAddSubgroup.relIndex (U1).toAddSubgroup ≠ 0 := by
    rw [verticalCoherentIndex1]
    exact (vlog% vertical_index1_ne_zero) C hregular hdim x v hx N hN
  obtain ⟨n, hn, _, hny⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hi hy
  have hmem : n • y ∈ Submodule.span ℝ (L1 : Set (originalHRMixedSpace C M 1)) :=
    Submodule.subset_span (R := ℝ)
      (s := (L1 : Set (originalHRMixedSpace C M 1))) hny.1
  have hmem' : (n : ℝ) • y ∈ Submodule.span ℝ
      (L1 : Set (originalHRMixedSpace C M 1)) := by
    simpa only [Nat.cast_smul_eq_nsmul] using hmem
  exact (Submodule.smul_mem_iff
    (Submodule.span ℝ (L1 : Set (originalHRMixedSpace C M 1)))
    (x := y) (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)).mp hmem'

private theorem verticalCoherentCovolume1 :
    ZLattice.covolume (E := originalHRMixedSpace C M 1) L1 μ1 / ZLattice.covolume (E := originalHRMixedSpace C M 1) U1 μ1 = (I1 : ℝ) := by
  classical
  letI : Module.Finite ℤ U1 := ZLattice.module_finite ℝ (E := originalHRMixedSpace C M 1) U1
  letI : Module.Free ℤ U1 := ZLattice.module_free ℝ (E := originalHRMixedSpace C M 1) U1
  letI : Module.Finite ℤ L1 := ZLattice.module_finite ℝ (E := originalHRMixedSpace C M 1) L1
  letI : Module.Free ℤ L1 := ZLattice.module_free ℝ (E := originalHRMixedSpace C M 1) L1
  let bU := Module.Free.chooseBasis ℤ U1
  let bLraw := Module.Free.chooseBasis ℤ L1
  let e := (bLraw.ofZLatticeBasis ℝ L1).indexEquiv (bU.ofZLatticeBasis ℝ U1)
  let bL := bLraw.reindex e
  let b0 := bU.ofZLatticeBasis ℝ U1
  have hU : ZLattice.covolume (E := originalHRMixedSpace C M 1) U1 μ1 = (μ1).real (ZSpan.fundamentalDomain b0) :=
    ZLattice.covolume_eq_measure_fundamentalDomain (E := originalHRMixedSpace C M 1) U1 μ1
      (ZLattice.isAddFundamentalDomain bU μ1)
  have hdet : |b0.det (fun j => (bL j : originalHRMixedSpace C M 1))| =
      ((L1).toAddSubgroup.relIndex (U1).toAddSubgroup : ℝ) := by
    rw [AddSubgroup.relIndex_eq_natAbs_det _ _
      (verticalCoherentLower1_le C hregular hdim x v hx N hN) bL bU,
      Nat.cast_natAbs, Int.cast_abs]
    congr 1
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
    exact bU.ofZLatticeBasis_repr_apply ℝ U1
      ⟨bL j, verticalCoherentLower1_le C hregular hdim x v hx N hN (bL j).property⟩ i
  apply (div_eq_iff (ZLattice.covolume_ne_zero (E := originalHRMixedSpace C M 1) U1 μ1)).mpr
  rw [ZLattice.covolume_eq_det_mul_measureReal (E := originalHRMixedSpace C M 1) L1 μ1 bL b0]
  change |b0.det (fun j => (bL j : originalHRMixedSpace C M 1))| *
    (μ1).real (ZSpan.fundamentalDomain b0) =
      (I1 : ℝ) * ZLattice.covolume (E := originalHRMixedSpace C M 1) U1 μ1
  rw [hdet, verticalCoherentIndex1, ← hU]

/-- The actual upper-coordinate covolume ratios have exactly the supported
Euler contribution, with both H1 torsions and the supported H1 retained. -/
theorem verticalCoherentCovolumeLogIdentity :
    Real.log (ZLattice.covolume (E := originalHRMixedSpace C M 0) L0 μ0 / ZLattice.covolume (E := originalHRMixedSpace C M 0) U0 μ0) -
      Real.log (ZLattice.covolume (E := originalHRMixedSpace C M 1) L1 μ1 / ZLattice.covolume (E := originalHRMixedSpace C M 1) U1 μ1) +
        Real.log (Nat.card TA : ℝ) - Real.log (Nat.card TB : ℝ) =
      Real.log (Nat.card (Q 0) : ℝ) - Real.log (Nat.card (Q 1) : ℝ) := by
  rw [verticalCoherentCovolume0, verticalCoherentCovolume1]
  exact verticalFiniteIndexLogIdentity C hregular hdim x v hx N hN
end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalCoherentCovolumeLogIdentity
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
