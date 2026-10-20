import ActualOriginalNativeProfileSupportWeighted
import ActualOriginalArchInd1Global

/-!
# The original full native branch profile: actual all-place application

All finite inputs are the NEW actual correlated root/mu_(2ell)/Ind2/full-Ind1
hulls. Native selected0 weighted determinant coefficients are constructed
before embedding and own-stage mu, then raised to the PROVED same processionM
normalization. Original inverse rational sections are kept at every cover.

At infinity ALL actual native mu_(2ell) choices multiply the SAME original
completion pi-balls BEFORE the actual additive/procession action. Their whole
family is proved unchanged, so the EXISTING true least hull/exterior lines
are applicable. A single original all-place procession choice acts on both
finite and infinite packets; its projections are proved, not postulated.

This bounded arithmetic family is not identified with canonical EtTh eta,
whole all-log/Ind3 U, the horizontal Theta-link or original-q membership.
-/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalNativeProfileGlobal
open NumberField Module CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedDeterminant
open ActualSourceCommonRootNormalization ActualLocalFieldRealization
open scoped TensorProduct Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)

section ArchBranch
open ActualInitialThetaWeightedArch
local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v

/-- Original native root/sign branches shared by positive label and infinite place. -/
abbrev ArchBranches := ∀ _j : GaussianLabel D, ∀ w : InfinitePlace (ModField D),
  rootsOfUnity (2*D.ℓ) (D.V.sectInf w).Completion

def trivialArchBranches : ArchBranches D := fun _ _ => 1

/-- EVERY native branch has modulus1 in its ACTUAL original completion. -/
theorem archBranch_norm (b : ArchBranches D) (j : GaussianLabel D)
    (w : InfinitePlace (ModField D)) :
    ‖((b j w).val : (D.V.sectInf w).Completion)‖ = 1 := by
  have h := congrArg (fun a : (D.V.sectInf w).Completionˣ =>
    ‖(a : (D.V.sectInf w).Completion)‖)
      ((mem_rootsOfUnity (2*D.ℓ) _).mp (b j w).property)
  simp only [Units.val_pow_eq_pow_val,norm_pow,Units.val_one,norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (by have h := D.prime.five_le; change 2*D.prime.ℓ ≠ 0; omega)).mp h

/-- Same distinguished positive source factor, with choices shared across tuples. -/
def archFactorUnits (b : ArchBranches D) (t : ArchTuple D i) :
    ∀ a : Label D i, (Factor D i t a)ˣ := by
  classical
  exact Function.update (fun _ => 1) (distinguished D i) (b i (t (distinguished D i))).val

theorem archFactorUnits_norm (b : ArchBranches D) (t : ArchTuple D i) (a : Label D i) :
    ‖(archFactorUnits D i b t a : Factor D i t a)‖ = 1 := by
  classical
  by_cases h : a = distinguished D i
  · subst a
    simpa only [archFactorUnits,Function.update_self] using archBranch_norm D b i (t (distinguished D i))
  · simp only [archFactorUnits,Function.update_of_ne h,Units.val_one,norm_one]

/-- Actual native branch multiplication in the completion factors, BEFORE Ind1. -/
def archBranchComponent (b : ArchBranches D) (t : ArchTuple D i) :
    ActualInitialThetaWeightedArch.Packet D i t ≃ₗ[ℝ]
      ActualInitialThetaWeightedArch.Packet D i t :=
  PiTensorProduct.congr (fun a => (archFactorUnits D i b t a).mulLeftLinearEquiv ℝ _)

def archBranchAction (b : ArchBranches D) :
    ActualOriginalArchInd1Tensor.WholePacket D i ≃ₗ[ℝ]
      ActualOriginalArchInd1Tensor.WholePacket D i :=
  LinearEquiv.piCongrRight (archBranchComponent D i b)

/-- Genuine tensor multiplication preserves the literal source balls before
ANY additive map; no commutation with an Ind1 choice is asserted. -/
theorem archBranchAction_shell (b : ArchBranches D) :
    archBranchAction D i b '' ActualOriginalArchInd1Tensor.shell D i ⊆
      ActualOriginalArchInd1Tensor.shell D i := by
  rintro _ ⟨x,hx,rfl⟩ t
  obtain ⟨z,hz,he⟩ := hx t
  change archBranchComponent D i b t (x t) ∈ elementaryRegion D i t
  rw [he]
  refine ⟨fun a => (archFactorUnits D i b t a).val * z a,?_,?_⟩
  · intro a
    rw [norm_mul,archFactorUnits_norm,one_mul]
    exact hz a
  · change PiTensorProduct.congr _ (PiTensorProduct.tprod ℝ z) = _
    rw [PiTensorProduct.congr_tprod]
    rfl

theorem archBranchAction_trivial (x : ActualOriginalArchInd1Tensor.WholePacket D i) :
    archBranchAction D i (trivialArchBranches D) x = x := by
  classical
  funext t
  change archBranchComponent D i (trivialArchBranches D) t (x t) = x t
  generalize x t = y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r z =>
    rw [map_smul]
    change r • PiTensorProduct.congr _ (PiTensorProduct.tprod ℝ z) = _
    rw [PiTensorProduct.congr_tprod]
    simp [archFactorUnits,trivialArchBranches]
  | add y z hy hz => rw [map_add,hy,hz]

/-- ENTIRE original native branch family on the same infinite-completion inputs. -/
def archNativeRegion : Set (ActualOriginalArchInd1Tensor.WholePacket D i) :=
  ⋃ b : ArchBranches D,
    archBranchAction D i b '' ActualOriginalArchInd1Tensor.shell D i

/-- No old smaller-family upper bound: every new native branch was handled above. -/
theorem archNativeRegion_eq_shell :
    archNativeRegion D i = ActualOriginalArchInd1Tensor.shell D i := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨b,hx⟩ := Set.mem_iUnion.mp hx
    exact archBranchAction_shell D i b hx
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨trivialArchBranches D,x,hx,archBranchAction_trivial D i x⟩
end ArchBranch

section SameAllPlaceProcession
/-- ALL original finite packets and actual arch completion tensors, before any det. -/
abbrev AllPlacePacket := (∀ p : Nat.Primes, ActualInitialThetaSourcePacket.Packet D p i) ×
  ActualOriginalArchInd1Tensor.WholePacket D i

def inputRegion : Set (AllPlacePacket D i) :=
  {x | (∀ p, x.1 p ∈ ActualInitialThetaNativeProfileInd1.correlatedRegion D logs p htwo i) ∧
    x.2 ∈ archNativeRegion D i}

/-- ONE actual procession E acts at EVERY finite and infinite place. Its capsule
permutation is literally the same finite/arch permutation in the existing source API. -/
def allPlaceAction (E : ActualOriginalArchInd1Tensor.ProcessionChoice D logs)
    (x : AllPlacePacket D i) : AllPlacePacket D i :=
  (fun p => ActualInitialThetaInd1Binding.action D logs E.finite p i (x.1 p),
    ActualOriginalArchInd1Tensor.action D i
      (ActualOriginalArchInd1Tensor.packetChoice D logs i E) x.2)

def allPlaceRegion : Set (AllPlacePacket D i) :=
  ⋃ E : ActualOriginalArchInd1Tensor.ProcessionChoice D logs,
    allPlaceAction D logs i E '' inputRegion D logs htwo i

/-- Finite projection retains the ENTIRE NEW native-profile orbit with its
original correlations; no old root-only family is substituted. -/
theorem finite_projection (p : Nat.Primes) :
    (fun x : AllPlacePacket D i => x.1 p) '' allPlaceRegion D logs htwo i =
      ActualInitialThetaNativeProfileInd1.region D logs p htwo i := by
  classical
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨z,hz,hy⟩ := hy
    unfold allPlaceRegion at hz
    obtain ⟨E,x,hx,he⟩ := Set.mem_iUnion.mp hz
    rw [← hy,← he]
    exact ActualInitialThetaNativeProfileInd1.action_mem D logs p htwo i E.finite (hx.1 p)
  · intro y hy
    unfold ActualInitialThetaNativeProfileInd1.region at hy
    obtain ⟨E,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    let f : ∀ q : Nat.Primes, ActualInitialThetaSourcePacket.Packet D q i :=
      Function.update (fun _ => 0) p x
    let z : ActualOriginalArchInd1Tensor.WholePacket D i :=
      fun t => ActualInitialThetaWeightedArch.piTensor D i t
    have hf : ∀ q, f q ∈ ActualInitialThetaNativeProfileInd1.correlatedRegion D logs q htwo i := by
      intro q
      by_cases h : q = p
      · subst q; simpa only [f,Function.update_self] using hx
      · simpa only [f,Function.update_of_ne h] using
          ActualInitialThetaNativeProfileInd1.zero_mem_correlated D logs q htwo i
    have hz : z ∈ archNativeRegion D i := by
      rw [archNativeRegion_eq_shell]
      exact fun t => ActualInitialThetaWeightedArch.piTensor_mem D i t
    let A : ActualOriginalArchInd1Tensor.ProcessionChoice D logs :=
      ⟨E,fun _ _ w => ActualOriginalArchInd1Native.identity D (D.V.sectInf w)⟩
    refine ⟨allPlaceAction D logs i A (f,z),Set.mem_iUnion.mpr ⟨A,(f,z),⟨hf,hz⟩,rfl⟩,?_⟩
    change ActualInitialThetaInd1Binding.action D logs E p i (f p) = _
    simp only [f,Function.update_self]

/-- Infinite projection retains actual native branches BEFORE full actual TM
classes/lifts, using the SAME all-place procession choices as the finite side. -/
theorem arch_projection :
    (fun x : AllPlacePacket D i => x.2) '' allPlaceRegion D logs htwo i =
      ActualOriginalArchInd1Tensor.region D logs i := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨z,hz,hy⟩ := hy
    unfold allPlaceRegion at hz
    obtain ⟨E,x,hx,he⟩ := Set.mem_iUnion.mp hz
    rw [← hy,← he]
    refine Set.mem_iUnion.mpr ⟨E,x.2,?_,rfl⟩
    rw [← archNativeRegion_eq_shell D i]
    exact hx.2
  · intro y hy
    unfold ActualOriginalArchInd1Tensor.region at hy
    obtain ⟨E,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    let f : ∀ p : Nat.Primes, ActualInitialThetaSourcePacket.Packet D p i := fun _ => 0
    refine ⟨allPlaceAction D logs i E (f,x),Set.mem_iUnion.mpr ⟨E,(f,x),?_,rfl⟩,rfl⟩
    constructor
    · intro p; exact ActualInitialThetaNativeProfileInd1.zero_mem_correlated D logs p htwo i
    · rw [archNativeRegion_eq_shell]; exact hx

include R in
/-- The proved actual arch hull and its exterior lines apply to THIS enlarged
simultaneous all-place input family, without a new bound or metric premise. -/
theorem arch_component_eq (t : ActualInitialThetaWeightedArch.ArchTuple D i) :
    (fun x : AllPlacePacket D i => x.2 t) '' allPlaceRegion D logs htwo i =
      ActualInitialThetaWeightedArch.elementaryRegion D i t := by
  have h := ActualOriginalArchInd1Tensor.componentRegion_eq D logs i R t
  change (fun x : ActualOriginalArchInd1Tensor.WholePacket D i => x t) ''
    ActualOriginalArchInd1Tensor.region D logs i = _ at h
  rw [← arch_projection D logs htwo i] at h
  simpa only [Set.image_image,Function.comp_apply] using h
end SameAllPlaceProcession

section CommonNative
variable (p : Nat.Primes)
local instance nativePrime (w : ModFiber D p) : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ActualOriginalNativeProfileSupportWeighted.nativePrime D p w
local instance nativePadic (w : ModFiber D p) : Algebra ℚ_[p] (NativeField D p w) :=
  ActualOriginalNativeProfileSupportWeighted.nativePadic D p w
local instance nativeBlockAlgebra (w : ModFiber D p) (tail : Tail D p i) :
    Algebra (NativeField D p w) (Block D p i w tail) :=
  ActualOriginalNativeProfileSupportWeighted.nativeBlockAlgebra D i p w tail

/-- True norm covariance of EACH actual NEW derived selected0 hull. -/
theorem block_scalar_coefficient (w : ModFiber D p) (tail : Tail D p i)
    (s : (NativeField D p w)ˣ) :
    Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s *
        ActualOriginalNativeProfileSupportWeighted.blockHull D logs htwo i R p w tail) =
      s ^ blockRank D p i w tail *
        ActualOriginalNativeProfileSupportWeighted.blockCoefficient D logs htwo i R p w tail := by
  apply Units.ext
  change Algebra.norm (NativeField D p w)
    (algebraMap (NativeField D p w) (Block D p i w tail) s *
      (ActualOriginalNativeProfileSupportWeighted.blockHull D logs htwo i R p w tail).val) = _
  rw [map_mul,Algebra.norm_algebraMap]
  rfl

/-- Scalar multiplication occurs on the actual hull BEFORE its true determinant. -/
def scalarCoefficient (w : ModFiber D p) (s : (NativeField D p w)ˣ) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i,
    (Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s *
        ActualOriginalNativeProfileSupportWeighted.blockHull D logs htwo i R p w tail)) ^ weight D p i w tail

theorem raw_coefficient_scalar (w : ModFiber D p) (s : (NativeField D p w)ˣ) :
    scalarCoefficient D logs htwo i R p w s = s ^ nativePower D p i w *
      ActualOriginalNativeProfileSupportWeighted.coefficient D logs htwo i R p w := by
  classical
  unfold scalarCoefficient
  calc
    (∏ tail : Tail D p i,
      (Units.map (Algebra.norm (NativeField D p w))
        (scalarBlock D p i w tail s *
          ActualOriginalNativeProfileSupportWeighted.blockHull D logs htwo i R p w tail)) ^
            weight D p i w tail) =
      ∏ tail : Tail D p i,
        (s ^ blockRank D p i w tail *
          ActualOriginalNativeProfileSupportWeighted.blockCoefficient D logs htwo i R p w tail) ^
            weight D p i w tail := by
      apply Finset.prod_congr rfl
      intro tail _
      exact congrArg (fun x => x ^ weight D p i w tail)
        (block_scalar_coefficient D logs htwo i R p w tail s)
    _ = _ := by
      simp only [mul_pow,Finset.prod_mul_distrib]
      congr 1
      calc
        (∏ tail : Tail D p i, (s ^ blockRank D p i w tail) ^ weight D p i w tail) =
          ∏ tail : Tail D p i, s ^ (weight D p i w tail * blockRank D p i w tail) := by
          apply Finset.prod_congr rfl
          intro tail _
          rw [← pow_mul,Nat.mul_comm]
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- SAME derived common tensor enlargement, applied to THESE NEW native determinants. -/
def coefficient (w : ModFiber D p) : (NativeField D p w)ˣ :=
  ActualOriginalNativeProfileSupportWeighted.coefficient D logs htwo i R p w ^ processionEnlargement D p i

theorem coefficient_scalar (w : ModFiber D p) (s : (NativeField D p w)ˣ) :
    scalarCoefficient D logs htwo i R p w s ^ processionEnlargement D p i =
      s ^ (nativePower D p i w * processionEnlargement D p i) * coefficient D logs htwo i R p w := by
  rw [raw_coefficient_scalar,mul_pow,← pow_mul]
  rfl

theorem native_exponent (w : ModFiber D p) :
    ActualInitialThetaWeightedPower.selectedDegree D p w *
      (nativePower D p i w * processionEnlargement D p i) = processionM D :=
  nativePower_procession D p i w

def fieldCoefficient (w : ModFiber D p) : (localField D p w)ˣ :=
  ActualOriginalNativeProfileSupportWeighted.fieldCoefficient D logs htwo i R p w ^ processionEnlargement D p i

def ambientCoefficient (w : ModFiber D p) : (PadicAlgCl p)ˣ :=
  ActualOriginalNativeProfileSupportWeighted.ambientCoefficient D logs htwo i R p w ^ processionEnlargement D p i

theorem fieldCoefficient_native (w : ModFiber D p) :
    Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
      (coefficient D logs htwo i R p w) = fieldCoefficient D logs htwo i R p w := map_pow _ _ _

theorem ambientCoefficient_native (w : ModFiber D p) :
    Units.map (completionEmbedding p (D.V.sectFin w.val)).toMonoidHom
      (coefficient D logs htwo i R p w) = ambientCoefficient D logs htwo i R p w := map_pow _ _ _

@[simp] theorem fieldCoefficient_val (w : ModFiber D p) :
    (((fieldCoefficient D logs htwo i R p w).val : localField D p w) : PadicAlgCl p) =
      (ambientCoefficient D logs htwo i R p w).val := rfl

def divisor (w : ModFiber D p) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)),
    PAdicGalois.gammaQ.neg_mem (ord_mem_gammaQ p (ambientCoefficient D logs htwo i R p w))⟩

theorem divisor_power (w : ModFiber D p) : (divisor D logs htwo i R p w : ℝ) =
    (processionEnlargement D p i : ℝ) *
      (ActualOriginalNativeProfileSupportWeighted.divisor D logs htwo i R p w : ℝ) := by
  change -PAdicGalois.ord p ((processionEnlargement D p i) • Additive.ofMul
    (ActualOriginalNativeProfileSupportWeighted.ambientCoefficient D logs htwo i R p w)) = _
  rw [map_nsmul]
  simp only [nsmul_eq_mul]
  unfold ActualOriginalNativeProfileSupportWeighted.divisor
  ring

def determinantObject (w : ModFiber D p) : PAdicGalois.FrobPf p (localField D p w) :=
  ⟨OrbitObj.top,divisor D logs htwo i R p w⟩

/-- ACTUAL inverse native common-power determinant, at every fixed PREQUOTIENT stage. -/
def inverseSection (w : ModFiber D p) (A : ActualInitialThetaWeightedInd1Local.Base D p w) :
    (ActualInitialThetaWeightedInd1Local.Functions D p w).obj A := by
  let q := (fieldCoefficient D logs htwo i R p w)⁻¹
  let a := Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom q
  refine ⟨Additive.ofMul a,ord_mem_gammaQ p a,?_⟩
  intro σ _
  change σ • a = a
  apply Units.ext
  exact σ.commutes (q : localField D p w)

theorem inverseSection_pullback (w : ModFiber D p)
    {A B : ActualInitialThetaWeightedInd1Local.Base D p w} (f : A ⟶ B) :
    (ActualInitialThetaWeightedInd1Local.Functions D p w).pb f
      (inverseSection D logs htwo i R p w B) = inverseSection D logs htwo i R p w A := by
  apply Subtype.ext
  let q := (fieldCoefficient D logs htwo i R p w)⁻¹
  change (OrbitHom.rep f) •
    Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom q =
      Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom q
  apply Units.ext
  exact (OrbitHom.rep f).commutes (q : localField D p w)

theorem inverseSection_divisor (w : ModFiber D p) (A : ActualInitialThetaWeightedInd1Local.Base D p w) :
    (ActualInitialThetaWeightedInd1Local.Divisor D p w).app A
      (inverseSection D logs htwo i R p w A) = divisor D logs htwo i R p w := by
  apply Subtype.ext
  change PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)⁻¹) = _
  exact map_neg (PAdicGalois.ord p) (Additive.ofMul (ambientCoefficient D logs htwo i R p w))

/-- Source original2ell root data retained; no power is moved through additive actions. -/
theorem original_root_processionM (w : FinitePlace D.Kt)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    z ^ processionM D = qrootUnit D htwo w ^ processionM D := rootFiber_processionM D htwo w hz
end CommonNative

section GlobalApplication
open ActualInitialThetaWeightedInd1Common (ArchLine archAction)
variable (QI : Iut.QPilotInputs D)
local instance (w : InfinitePlace (ModField D)) : Module.Finite ℂ (ArchLine D i w) :=
  ActualInitialThetaWeightedInd1Common.arch_finite D i w
local instance (w : InfinitePlace (ModField D)) : NormedAddCommGroup (ArchLine D i w) :=
  ActualInitialThetaWeightedInd1Common.arch_normedGroup D i w
local instance (w : InfinitePlace (ModField D)) : NormedSpace ℂ (ArchLine D i w) :=
  ActualInitialThetaWeightedInd1Common.arch_normedSpace D i w

/-- NEW actual common-power native object at EVERY original finite place. -/
def allFiniteObject (w : FinitePlace (ModField D)) :
    ActualNonarchGlobalCollection.LocalOrdinary D.V.sectFin w :=
  determinantObject D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩

@[simp] theorem allFiniteObject_base (w : FinitePlace (ModField D)) :
    (allFiniteObject D logs htwo i R w).base = OrbitObj.top := rfl

include QI in
/-- Cofinite support is DERIVED for THESE NEW common-power objects. -/
theorem finite_support :
    (Function.support (ActualNonarchGlobalCollection.divisorCoordinate D.V.sectFin
      (allFiniteObject D logs htwo i R))).Finite := by
  apply (ActualOriginalNativeProfileSupportWeighted.allFinite_support D logs htwo i R QI).subset
  intro w hw
  by_contra hn
  have hz : ((ActualOriginalNativeProfileSupportWeighted.allFiniteObject D logs htwo i R w).α : ℝ) = 0 :=
    not_ne_iff.mp hn
  apply hw
  change (divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ : ℝ) = 0
  rw [divisor_power]
  change _ * ((ActualOriginalNativeProfileSupportWeighted.allFiniteObject D logs htwo i R w).α : ℝ) = 0
  rw [hz,mul_zero]

/-- Actual all-place cQ3 assembly of NEW finite objects and the TRUE existing
common-power tensors of the arch hull exterior lines justified above. -/
def collection :=
  ActualArchGlobalLocalization.determinantCollection D.V.sectFin
    (allFiniteObject D logs htwo i R) (allFiniteObject_base D logs htwo i R)
    (ArchLine D i) (archAction D i) (finite_support D logs htwo i R QI)

def globalObject : GlobalRealified (ModField D) := (collection D logs htwo i R QI).globalObj

/-- EVERY actual finite/arch local-object decoration retains its localization
isomorphism to the SAME global object, with the original native rho functors. -/
def localizationIso (v : ActualArchGlobalLocalization.AllPlaces (F := ModField D)) :
    (ActualArchGlobalLocalization.realification D.V.sectFin v).obj
        ((collection D logs htwo i R QI).localObj v).obj ≅
      (ActualArchGlobalLocalization.localization D.V.sectFin v).obj
        (globalObject D logs htwo i R QI) :=
  (collection D logs htwo i R QI).localization v

theorem global_finite_coordinate (w : FinitePlace (ModField D)) :
    (globalObject D logs htwo i R QI).α.1 w =
      (divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ : ℝ) /
        ActualNonarchGlobalCollection.scale D.V.sectFin w := rfl

/-- Correct native rho at infinity, with its actual real/complex degree. -/
theorem global_arch_coordinate (w : InfinitePlace (ModField D)) :
    (globalObject D logs htwo i R QI).α.2 w =
      Real.log ‖(archProcessionCoefficient D i w : ℂ)‖ / ActualArchGlobalLocalization.archScale w := by
  have h := ActualArchGlobalLocalization.determinantCollection_arch_coordinate D.V.sectFin
    (allFiniteObject D logs htwo i R) (allFiniteObject_base D logs htwo i R)
    (ArchLine D i) (archAction D i) (finite_support D logs htwo i R QI) w
  rw [ActualInitialThetaWeightedInd1Common.arch_determinant] at h
  exact h

theorem global_arch_pos (w : InfinitePlace (ModField D)) :
    0 < (globalObject D logs htwo i R QI).α.2 w := by
  rw [global_arch_coordinate]
  exact div_pos (Real.log_pos
    (ActualInitialThetaWeightedInd1Common.arch_coefficient_norm_gt_one D i w))
    (ActualArchGlobalLocalization.archScale_pos w)

/-- Native sections at EVERY original cover have the actual local divisor
used by THIS all-place assembly. Own-stage quotient is performed afterwards. -/
theorem allFiniteSection_divisor (w : FinitePlace (ModField D))
    (A : ActualInitialThetaWeightedInd1Local.Base D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩) :
    (ActualInitialThetaWeightedInd1Local.Divisor D
      (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩).app A
        (inverseSection D logs htwo i R
          (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ A) =
      (allFiniteObject D logs htwo i R w).α :=
  inverseSection_divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w, rfl⟩ A
end GlobalApplication
end Iut.SourceFaithful.ActualOriginalNativeProfileGlobal
