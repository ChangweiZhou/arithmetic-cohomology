import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.DRR.Divisor.TwistUnitIdealCore
import FaltingsRRCanonicalDualInsertionRow
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineResidue
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.RelativeCanonical.PullbackLocalFramesCore
import RequestProject.SerreLambda.ArithmeticAmplitude
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement


/-! Concrete second receiver for the accepted
vertical finite-index proof. ONLY its geometric receiver changes to the
literal original Cartier row twistDown(iV,L) -> L -> iV_* iV^*L.
The finite-index/cardinality cancellation bodies below are unchanged from
FaltingsRRVerticalFiniteIndex. Both Q0 and Q1 remain. No arbitrary exact row,
index, norm, duality, or canonical-degree premise is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus ArithCoh.DRR ArithCoh.TwistGeneration
open scoped nonZeroDivisors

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

/-- Literal Cartier restriction row. The redundant geometric parameters
are retained solely so the existing exact finite-index application bodies
keep their original argument order. -/
def verticalCartierOriginalRow
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) : ShortComplex C.X.Modules :=
  ArithCoh.DRR.Divisor.insertionSequence (originalVerticalComponentImmersion C x v hx) N

/-- Exactness is the original kernel/closed-unit-epi exactness. -/
theorem verticalCartierOriginalRow_shortExact :
    (verticalCartierOriginalRow C hregular hdim x v hx N hN).ShortExact := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hEpi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N) :=
    ArithCoh.DRR.Divisor.closedImmersion_unit_epi i N hN
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N))
    (by
      change Mono (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N))
      infer_instance) hEpi

private abbrev verticalCartierRow := verticalCartierOriginalRow
  C hregular hdim x v hx N hN
private abbrev verticalCartierAbRow :=
  (verticalCartierRow C hregular hdim x v hx N hN).map (moduleSheafToAb C.X)
private theorem verticalCartierAbRow_exact :
    (verticalCartierAbRow C hregular hdim x v hx N hN).ShortExact :=
  (verticalCartierOriginalRow_shortExact
    C hregular hdim x v hx N hN).map_of_exact (moduleSheafToAb C.X)

abbrev verticalCartierA (q : ℕ) :=
  HR (baseHom C.f) (verticalCartierRow C hregular hdim x v hx N hN).X₁ q
abbrev verticalCartierB (q : ℕ) :=
  HR (baseHom C.f) (verticalCartierRow C hregular hdim x v hx N hN).X₂ q
abbrev verticalCartierQ (q : ℕ) :=
  HR (baseHom C.f) (verticalCartierRow C hregular hdim x v hx N hN).X₃ q
private abbrev verticalCartierActA := baseAction (baseHom C.f)
  (verticalCartierRow C hregular hdim x v hx N hN).X₁
private abbrev verticalCartierActB := baseAction (baseHom C.f)
  (verticalCartierRow C hregular hdim x v hx N hN).X₂
private abbrev verticalCartierActQ := baseAction (baseHom C.f)
  (verticalCartierRow C hregular hdim x v hx N hN).X₃

private theorem verticalCartier_f_comm (r : 𝓞 K) :
    (verticalCartierActA C hregular hdim x v hx N hN).act r ≫
        (verticalCartierAbRow C hregular hdim x v hx N hN).f =
      (verticalCartierAbRow C hregular hdim x v hx N hN).f ≫
        (verticalCartierActB C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalCartierRow C hregular hdim x v hx N hN).f r
private theorem verticalCartier_g_comm (r : 𝓞 K) :
    (verticalCartierActB C hregular hdim x v hx N hN).act r ≫
        (verticalCartierAbRow C hregular hdim x v hx N hN).g =
      (verticalCartierAbRow C hregular hdim x v hx N hN).g ≫
        (verticalCartierActQ C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalCartierRow C hregular hdim x v hx N hN).g r

def verticalCartierF (q : ℕ) :
    verticalCartierA C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalCartierB C hregular hdim x v hx N hN q :=
  H'mapR (verticalCartierActA C hregular hdim x v hx N hN)
    (verticalCartierActB C hregular hdim x v hx N hN)
    (verticalCartierAbRow C hregular hdim x v hx N hN).f
    (verticalCartier_f_comm C hregular hdim x v hx N hN) q ⊤
private def verticalCartierG (q : ℕ) :
    verticalCartierB C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalCartierQ C hregular hdim x v hx N hN q :=
  H'mapR (verticalCartierActB C hregular hdim x v hx N hN)
    (verticalCartierActQ C hregular hdim x v hx N hN)
    (verticalCartierAbRow C hregular hdim x v hx N hN).g
    (verticalCartier_g_comm C hregular hdim x v hx N hN) q ⊤
private def verticalCartierDelta :
    verticalCartierQ C hregular hdim x v hx N hN 0 →ₗ[𝓞 K]
      verticalCartierA C hregular hdim x v hx N hN 1 :=
  extConnR (verticalCartierAbRow_exact C hregular hdim x v hx N hN)
    (verticalCartierActA C hregular hdim x v hx N hN)
    (verticalCartierActB C hregular hdim x v hx N hN)
    (verticalCartierActQ C hregular hdim x v hx N hN)
    (verticalCartier_f_comm C hregular hdim x v hx N hN)
    (verticalCartier_g_comm C hregular hdim x v hx N hN) 0 ⊤

local notation "A" q:arg => verticalCartierA C hregular hdim x v hx N hN q
local notation "B" q:arg => verticalCartierB C hregular hdim x v hx N hN q
local notation "Q" q:arg => verticalCartierQ C hregular hdim x v hx N hN q
local notation "f" q:arg => verticalCartierF C hregular hdim x v hx N hN q
local notation "g" q:arg => verticalCartierG C hregular hdim x v hx N hN q
local notation "δ" => verticalCartierDelta C hregular hdim x v hx N hN

theorem verticalCartier_f0_injective : Function.Injective ((f 0)) :=
  H'mapR_f_zero_injective (verticalCartierAbRow_exact C hregular hdim x v hx N hN)
    _ _ (verticalCartier_f_comm C hregular hdim x v hx N hN) ⊤

private theorem verticalCartier_fg_exact (q : ℕ) : Function.Exact (f q) (g q) :=
  LinearMap.exact_iff.mpr (range_H'mapR_f_eq_ker_H'mapR_g
    (verticalCartierAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (verticalCartier_f_comm C hregular hdim x v hx N hN)
    (verticalCartier_g_comm C hregular hdim x v hx N hN) q ⊤).symm
private theorem verticalCartier_gδ_exact : Function.Exact ((g 0)) δ :=
  LinearMap.exact_iff.mpr (range_H'mapR_g_eq_ker_extConnR
    (verticalCartierAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (verticalCartier_f_comm C hregular hdim x v hx N hN)
    (verticalCartier_g_comm C hregular hdim x v hx N hN) 0 ⊤).symm
private theorem verticalCartier_δf_exact : Function.Exact δ ((f 1)) :=
  LinearMap.exact_iff.mpr (range_extConnR_eq_ker_H'mapR_f
    (verticalCartierAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (verticalCartier_f_comm C hregular hdim x v hx N hN)
    (verticalCartier_g_comm C hregular hdim x v hx N hN) ⊤ 0).symm

/-- This is the terminal map B1 -> Q1, not the generally nonsurjective A1 -> B1. -/
private theorem verticalCartier_g1_surjective : Function.Surjective ((g 1)) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hI := originalRegularModel_componentImmersionIdeal_locallyRankOne
    C hregular hdim x v hx
  letI : Subsingleton (A 2) :=
    ArithCoh.SerreLambda.arithmetic_HR_subsingleton C
      (ArithCoh.DRR.Divisor.twistDown i N)
      (ArithCoh.DRR.Divisor.locallyRankOne_twistDown i N hI hN) 2 (by omega)
  rw [← LinearMap.range_eq_top]
  change LinearMap.range (H'mapR _ _ _ _ 1 ⊤) = ⊤
  rw [range_H'mapR_g_eq_ker_extConnR
    (verticalCartierAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (verticalCartier_f_comm C hregular hdim x v hx N hN)
    (verticalCartier_g_comm C hregular hdim x v hx N hN) 1 ⊤,
    LinearMap.ker_eq_top]
  ext a
  exact Subsingleton.elim _ _

theorem verticalCartier_Q_finite (q : ℕ) : Finite (Q q) := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := N
  let p := originalVerticalComponentToResidueField C x v hx
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hM : LocallyRankOne M := hN
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite k (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx
      ((Scheme.Modules.pullback i).obj M) (pullback_locallyRankOne i M hM) q
  letI : Finite (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) :=
    Module.finite_of_finite k
  letI : Finite (HR (baseHom (i ≫ C.f)) ((Scheme.Modules.pullback i).obj M) q) :=
    (inferInstance : Finite (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q))
  exact Finite.of_equiv (HR (baseHom (i ≫ C.f)) ((Scheme.Modules.pullback i).obj M) q)
    (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
      i ((Scheme.Modules.pullback i).obj M) q C.f).toEquiv.symm

abbrev verticalCartierTorA := Submodule.torsion (𝓞 K) (A 1)
abbrev verticalCartierTorB := Submodule.torsion (𝓞 K) (B 1)
local notation "TA" => verticalCartierTorA C hregular hdim x v hx N hN
local notation "TB" => verticalCartierTorB C hregular hdim x v hx N hN

/-- Finite supported Q0 kills the actual kernel through the original delta. -/
private theorem verticalCartier_kernel_torsion (a : A 1) (ha : (f 1) a = 0) : a ∈ TA := by
  letI := verticalCartier_Q_finite C hregular hdim x v hx N hN 0
  obtain ⟨q, rfl⟩ := (verticalCartier_δf_exact C hregular hdim x v hx N hN a).mp ha
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(Nat.card (Q 0) : 𝓞 K), mem_nonZeroDivisors_of_ne_zero (by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card (Q 0) ≠ 0))⟩, ?_⟩
  change (Nat.card (Q 0) : 𝓞 K) • δ q = 0
  rw [← map_smul, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero', map_zero]

private theorem verticalCartier_torsion_preimage (a : A 1) : (f 1) a ∈ TB ↔ a ∈ TA := by
  constructor
  · intro ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha
    have hz : (f 1) ((r : 𝓞 K) • a) = 0 := by rw [map_smul]; exact hr
    obtain ⟨s, hs⟩ := (Submodule.mem_torsion_iff _).mp
      (verticalCartier_kernel_torsion C hregular hdim x v hx N hN _ hz)
    exact (Submodule.mem_torsion_iff _).mpr ⟨s * r, by
      change ((s : 𝓞 K) * (r : 𝓞 K)) • a = 0
      rw [mul_smul]; exact hs⟩
  · intro ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha
    change (r : 𝓞 K) • a = 0 at hr
    exact (Submodule.mem_torsion_iff _).mpr ⟨r, by
      change (r : 𝓞 K) • (f 1) a = 0
      rw [← map_smul, hr, map_zero]⟩

private def verticalCartierTorMap : TA →ₗ[𝓞 K] TB :=
  (((f 1)) ∘ₗ (TA).subtype).codRestrict _ (fun a =>
    (verticalCartier_torsion_preimage C hregular hdim x v hx N hN a).mpr a.2)
def verticalCartierFreeMap : (A 1 ⧸ TA) →ₗ[𝓞 K] (B 1 ⧸ TB) :=
  (TA).mapQ TB ((f 1)) (fun a ha =>
    (verticalCartier_torsion_preimage C hregular hdim x v hx N hN a).mpr ha)
local notation "t" => verticalCartierTorMap C hregular hdim x v hx N hN
local notation "ff" => verticalCartierFreeMap C hregular hdim x v hx N hN

theorem verticalCartier_free_injective : Function.Injective ff := by
  apply LinearMap.ker_eq_bot.mp
  ext a
  obtain ⟨a, rfl⟩ := (TA).mkQ_surjective a
  change (TB).mkQ ((f 1) a) = 0 ↔ (TA).mkQ a = 0
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    verticalCartier_torsion_preimage C hregular hdim x v hx N hN]

def verticalCartierIndex0 : ℕ := Nat.card (B 0 ⧸ LinearMap.range ((f 0)))
def verticalCartierIndex1 : ℕ := Nat.card ((B 1 ⧸ TB) ⧸ LinearMap.range ff)
local notation "I0" => verticalCartierIndex0 C hregular hdim x v hx N hN
local notation "I1" => verticalCartierIndex1 C hregular hdim x v hx N hN

private theorem verticalCartier_Q0_order : Nat.card (Q 0) = I0 * Nat.card (LinearMap.ker ((f 1))) := by
  have h0 : LinearMap.range ((f 0)) = LinearMap.ker ((g 0)) :=
    (LinearMap.exact_iff.mp (verticalCartier_fg_exact C hregular hdim x v hx N hN 0)).symm
  have hδ : LinearMap.ker δ = LinearMap.range ((g 0)) :=
    LinearMap.exact_iff.mp (verticalCartier_gδ_exact C hregular hdim x v hx N hN)
  have h1 : LinearMap.range δ = LinearMap.ker ((f 1)) :=
    (LinearMap.exact_iff.mp (verticalCartier_δf_exact C hregular hdim x v hx N hN)).symm
  have hI : I0 = Nat.card (LinearMap.range ((g 0))) := by
    change Nat.card (B 0 ⧸ LinearMap.range ((f 0))) = _
    rw [h0]
    exact Nat.card_congr ((g 0)).quotKerEquivRange.toEquiv
  have hd := Nat.card_congr (δ).quotKerEquivRange.toEquiv
  rw [h1] at hd
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker δ), hd, hδ, ← hI]

private def verticalCartierTorKernelEquiv : LinearMap.ker t ≃ₗ[𝓞 K] LinearMap.ker ((f 1)) := by
  let u : LinearMap.ker t →ₗ[𝓞 K] LinearMap.ker ((f 1)) :=
    { toFun := fun a => ⟨a.val.val, congrArg Subtype.val a.2⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  apply LinearEquiv.ofBijective u
  constructor
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun z : LinearMap.ker (f 1) => (z : A 1)) h
    change a.val.val = b.val.val at he
    exact he
  · intro a
    refine ⟨⟨⟨a.val, verticalCartier_kernel_torsion C hregular hdim x v hx N hN a a.2⟩,
      Subtype.ext a.2⟩, ?_⟩
    rfl

/-- The actual torsion image is H intersect TB inside (TB). -/
private theorem verticalCartier_torsion_range :
    (LinearMap.range t).toAddSubgroup =
      (LinearMap.range ((f 1))).toAddSubgroup.comap (TB).toAddSubgroup.subtype := by
  apply @AddSubgroup.ext TB (Submodule.addCommGroup TB).toAddGroup
  intro b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    have ht : a ∈ TA :=
      (verticalCartier_torsion_preimage C hregular hdim x v hx N hN a).mp (ha.symm ▸ b.2)
    exact ⟨⟨a, ht⟩, Subtype.ext ha⟩

/-- Quotienting by TB gives precisely the index of H+TB in full B1. -/
private theorem verticalCartier_free_index : I1 =
    ((LinearMap.range ((f 1))).toAddSubgroup ⊔ (TB).toAddSubgroup).index := by
  let q := (TB).mkQ
  have hmap : (LinearMap.range ff).toAddSubgroup =
      (LinearMap.range ((f 1))).toAddSubgroup.map q.toAddMonoidHom := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := (TA).mkQ_surjective a
      exact ⟨(f 1) a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
      exact ⟨(TA).mkQ a, rfl⟩
  have hk : q.toAddMonoidHom.ker = (TB).toAddSubgroup := by
    ext b
    exact Submodule.Quotient.mk_eq_zero TB
  change (LinearMap.range ff).toAddSubgroup.index = _
  rw [hmap, AddSubgroup.index_map, hk,
    AddMonoidHom.range_eq_top.mpr (TB).mkQ_surjective, AddSubgroup.index_top, mul_one]

private theorem verticalCartier_torsion_Q1_order :
    Nat.card TA * Nat.card (Q 1) =
      Nat.card (LinearMap.ker ((f 1))) * Nat.card TB * I1 := by
  let addTA : AddCommGroup TA := Submodule.addCommGroup TA
  let addTB : AddCommGroup TB := Submodule.addCommGroup TB
  letI : AddGroup TA := addTA.toAddGroup
  letI : AddGroup TB := addTB.toAddGroup
  letI : AddCommMonoid TA := addTA.toAddCommMonoid
  letI : AddCommMonoid TB := addTB.toAddCommMonoid
  let modTA : Module (𝓞 K) TA := Submodule.module TA
  let modTB : Module (𝓞 K) TB := Submodule.module TB
  letI : Module (𝓞 K) TA := modTA
  letI : Module (𝓞 K) TB := modTB
  let addB1 : AddCommGroup (B 1) := inferInstance
  let addQ1 : AddCommGroup (Q 1) := inferInstance
  letI : AddGroup (B 1) := addB1.toAddGroup
  letI : AddGroup (Q 1) := addQ1.toAddGroup
  letI : AddCommMonoid (B 1) := addB1.toAddCommMonoid
  letI : AddCommMonoid (Q 1) := addQ1.toAddCommMonoid
  let modB1 : Module (𝓞 K) (B 1) := inferInstance
  let modQ1 : Module (𝓞 K) (Q 1) := inferInstance
  letI : Module (𝓞 K) (B 1) := modB1
  letI : Module (𝓞 K) (Q 1) := modQ1
  let H := (LinearMap.range ((f 1))).toAddSubgroup
  let U := (TB).toAddSubgroup
  let quotientAdd : AddCommGroup (TA ⧸ LinearMap.ker t) :=
    @Submodule.Quotient.addCommGroup (𝓞 K) TA inferInstance addTA modTA (LinearMap.ker t)
  letI : AddCommGroup (TA ⧸ LinearMap.ker t) := quotientAdd
  letI : AddGroup (TA ⧸ LinearMap.ker t) := quotientAdd.toAddGroup
  letI : AddCommMonoid (TA ⧸ LinearMap.ker t) := quotientAdd.toAddCommMonoid
  letI : Module (𝓞 K) (TA ⧸ LinearMap.ker t) :=
    @Submodule.Quotient.module (𝓞 K) TA inferInstance addTA modTA (LinearMap.ker t)
  let rangeAdd : AddCommGroup (LinearMap.range t) := Submodule.addCommGroup (LinearMap.range t)
  letI : AddGroup (LinearMap.range t) := rangeAdd.toAddGroup
  letI : AddCommMonoid (LinearMap.range t) := rangeAdd.toAddCommMonoid
  letI : Module (𝓞 K) (LinearMap.range t) := Submodule.module (LinearMap.range t)
  let et := @LinearMap.quotKerEquivRange (𝓞 K) TA TB inferInstance
    addTA addTB modTA modTB t
  have hquot : Nat.card (TA ⧸ LinearMap.ker t) = Nat.card (LinearMap.range t) :=
    Nat.card_congr et.toEquiv
  have hker : Nat.card (LinearMap.ker t) = Nat.card (LinearMap.ker (f 1)) :=
    Nat.card_congr (verticalCartierTorKernelEquiv C hregular hdim x v hx N hN).toEquiv
  have hA := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker t)
  rw [hquot, hker] at hA
  have hB := (LinearMap.range t).toAddSubgroup.card_mul_index
  have hi : (LinearMap.range t).toAddSubgroup.index = H.relIndex U :=
    congrArg AddSubgroup.index (verticalCartier_torsion_range C hregular hdim x v hx N hN)
  rw [hi] at hB
  have hQ : Nat.card (Q 1) = H.index := by
    have hg : LinearMap.ker ((g 1)) = LinearMap.range ((f 1)) :=
      LinearMap.exact_iff.mp (verticalCartier_fg_exact C hregular hdim x v hx N hN 1)
    let qBAdd : AddCommGroup (B 1 ⧸ LinearMap.ker (g 1)) :=
      @Submodule.Quotient.addCommGroup (𝓞 K) (B 1) inferInstance addB1 modB1
        (LinearMap.ker (g 1))
    letI : AddCommGroup (B 1 ⧸ LinearMap.ker (g 1)) := qBAdd
    letI : AddGroup (B 1 ⧸ LinearMap.ker (g 1)) := qBAdd.toAddGroup
    letI : AddCommMonoid (B 1 ⧸ LinearMap.ker (g 1)) := qBAdd.toAddCommMonoid
    letI : Module (𝓞 K) (B 1 ⧸ LinearMap.ker (g 1)) :=
      @Submodule.Quotient.module (𝓞 K) (B 1) inferInstance addB1 modB1
        (LinearMap.ker (g 1))
    let eg := @LinearMap.quotKerEquivOfSurjective (𝓞 K) (B 1) (Q 1)
      inferInstance addB1 addQ1 modB1 modQ1 (g 1)
      (verticalCartier_g1_surjective C hregular hdim x v hx N hN)
    have e := Nat.card_congr eg.toEquiv
    rw [hg] at e
    exact e.symm
  have hchain : H.relIndex U * I1 = H.index := by
    rw [verticalCartier_free_index C hregular hdim x v hx N hN]
    have h := AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ U from le_sup_left)
    rw [AddSubgroup.relIndex_sup_left] at h
    exact h
  change Nat.card (LinearMap.range t) * H.relIndex U = Nat.card TB at hB
  rw [hA, hQ, ← hchain, ← hB]
  ring

/-- Actual verticalCartier finite-index cancellation, retaining the original Q1.
Indices refer to the actual H0 cokernel and actual free-H1 cokernel. -/
theorem verticalCartier_finite_index_identity :
    I0 * Nat.card TA * Nat.card (Q 1) =
      I1 * Nat.card TB * Nat.card (Q 0) := by
  rw [mul_assoc, verticalCartier_torsion_Q1_order C hregular hdim x v hx N hN,
    verticalCartier_Q0_order C hregular hdim x v hx N hN]
  ring



/-- The degree-zero cokernel embeds in the actual finite supported H0. -/
theorem verticalCartier_coker0_finite :
    Finite (B 0 ⧸ LinearMap.range (f 0)) := by
  letI := verticalCartier_Q_finite C hregular hdim x v hx N hN 0
  have h : LinearMap.range (f 0) = LinearMap.ker (g 0) :=
    (LinearMap.exact_iff.mp (verticalCartier_fg_exact C hregular hdim x v hx N hN 0)).symm
  rw [h]
  exact Finite.of_equiv (LinearMap.range (g 0))
    (LinearMap.quotKerEquivRange (g 0)).symm.toEquiv

/-- The full H1 cokernel is exactly the retained finite supported H1. -/
private theorem verticalCartier_fullCoker1_finite :
    Finite (B 1 ⧸ LinearMap.range (f 1)) := by
  letI := verticalCartier_Q_finite C hregular hdim x v hx N hN 1
  have h : LinearMap.range (f 1) = LinearMap.ker (g 1) :=
    (LinearMap.exact_iff.mp (verticalCartier_fg_exact C hregular hdim x v hx N hN 1)).symm
  rw [h]
  exact Finite.of_equiv (Q 1)
    (LinearMap.quotKerEquivOfSurjective (g 1)
      (verticalCartier_g1_surjective C hregular hdim x v hx N hN)).symm.toEquiv

/-- The free-H1 cokernel is an actual quotient of that full H1 cokernel. -/
theorem verticalCartier_freeCoker1_finite :
    Finite ((B 1 ⧸ TB) ⧸ LinearMap.range ff) := by
  letI := verticalCartier_fullCoker1_finite C hregular hdim x v hx N hN
  let β : B 1 →ₗ[𝓞 K] ((B 1 ⧸ TB) ⧸ LinearMap.range ff) :=
    (LinearMap.range ff).mkQ.comp (TB).mkQ
  have hk : LinearMap.range (f 1) ≤ LinearMap.ker β := by
    rintro _ ⟨a, rfl⟩
    change (LinearMap.range ff).mkQ (ff ((TA).mkQ a)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(TA).mkQ a, rfl⟩
  let π := (LinearMap.range (f 1)).liftQ β hk
  have hπ : Function.Surjective π := by
    intro z
    obtain ⟨y, hy⟩ := (LinearMap.range ff).mkQ_surjective z
    obtain ⟨b, hb⟩ := (TB).mkQ_surjective y
    refine ⟨(LinearMap.range (f 1)).mkQ b, ?_⟩
    change (LinearMap.range ff).mkQ ((TB).mkQ b) = z
    rw [hb, hy]
  exact Finite.of_surjective π hπ


/-- At O_X the existing unit-kernel comparison identifies the lower carrier
with the ACTUAL native ideal, not with a shorthand positive twist. -/
def verticalCartierUnitKernelIso :
    (verticalCartierOriginalRow C hregular hdim x v hx
      (SheafOfModules.unit C.X.ringCatSheaf) (originalUnit_locallyRankOne C.X)).X₁ ≅
    immersionIdealSheaf (originalVerticalComponentImmersion C x v hx) :=
  ArithCoh.DRR.Divisor.twistDownUnitIso _

/-- The original kernel comparison commutes with the literal ideal inclusion. -/
theorem verticalCartierUnitKernelIso_inclusion :
    (verticalCartierUnitKernelIso C hregular hdim x v hx).hom ≫
      immersionIdealInclusion (originalVerticalComponentImmersion C x v hx) =
    (verticalCartierOriginalRow C hregular hdim x v hx
      (SheafOfModules.unit C.X.ringCatSheaf) (originalUnit_locallyRankOne C.X)).f := by
  change (ArithCoh.DRR.Divisor.twistDownUnitIso _).hom ≫
    kernel.ι (structureSheafMap _) = kernel.ι _
  simp only [ArithCoh.DRR.Divisor.twistDownUnitIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι,
    kernelCompMono_inv, kernel.lift_ι]

theorem verticalCartierUnitKernelIso_inverse_inclusion :
    (verticalCartierUnitKernelIso C hregular hdim x v hx).inv ≫
      (verticalCartierOriginalRow C hregular hdim x v hx
        (SheafOfModules.unit C.X.ringCatSheaf) (originalUnit_locallyRankOne C.X)).f =
    immersionIdealInclusion (originalVerticalComponentImmersion C x v hx) := by
  rw [← verticalCartierUnitKernelIso_inclusion C hregular hdim x v hx,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

section CanonicalReceiver
variable (C' : LCIProjectiveFlatRelativeCurve K) [IsIntegral C'.X]
  (hregular' : ∀ y : C'.X,
    ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C'.X.presheaf.stalk y))
  (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
  (x' : {x : C'.X // ringKrullDim (C'.X.presheaf.stalk x) = 1})
  (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx' : C'.f x'.1 = originalFiniteBasePrime v')

/-- Literal S6 kernel-map row comparison; no replacement of its first arrow. -/
def verticalCartierCanonicalDualRowIso :
    let C₀ := C'.toProjectiveFlatRelativeCurve
    let i := originalVerticalComponentImmersion C₀ x' v' hx'
    let hI := originalRegularModel_componentImmersionIdeal_locallyRankOne
      C₀ hregular' hdim' x' v' hx'
    let hO := originalUnit_locallyRankOne C'.X
    canonicalDualInsertionRow C' i hI hO ≅
      verticalCartierOriginalRow C₀ hregular' hdim' x' v' hx'
        (ArithCoh.SerreLambda.arithmeticSerreTarget C' (immersionIdealSheaf i) hI)
        (ArithCoh.SerreLambda.arithmeticSerreTarget_locallyRankOne C' _ hI) :=
  canonicalDualInsertionRowIso C' _ _ _
end CanonicalReceiver

end ArithCoh.Faltings.RiemannRochConstruction

/- Named type and transitive axiom audits of the actual original Cartier row endpoints. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartierOriginalRow_shortExact
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartierOriginalRow_shortExact
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_f0_injective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_f0_injective
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_free_injective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_free_injective
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_finite_index_identity
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_finite_index_identity
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_coker0_finite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_coker0_finite
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_freeCoker1_finite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartier_freeCoker1_finite
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartierUnitKernelIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartierUnitKernelIso
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartierUnitKernelIso_inclusion
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartierUnitKernelIso_inclusion
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalCartierCanonicalDualRowIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.verticalCartierCanonicalDualRowIso
