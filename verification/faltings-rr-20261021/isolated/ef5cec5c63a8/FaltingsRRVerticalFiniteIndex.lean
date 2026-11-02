import FaltingsRRVerticalLiteralRowFirstApplication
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
import Lean.Util.CollectAxioms

/-! Private direct vertical RR application, SOURCE ONLY / UNCOMPILED.
The original literal vertical restriction row supplies all five maps.
Both supported H0 and H1 are retained. No Haar/chi identity, determinant
norm, rational-isomorphism scalar, or exactness premise is supplied. -/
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

private abbrev verticalRow := directVerticalOriginalRow
  C hregular hdim x v hx N hN
private abbrev verticalAbRow :=
  (verticalRow C hregular hdim x v hx N hN).map (moduleSheafToAb C.X)
private theorem verticalAbRow_exact :
    (verticalAbRow C hregular hdim x v hx N hN).ShortExact :=
  (directVerticalOriginalRow_shortExact
    C hregular hdim x v hx N hN).map_of_exact (moduleSheafToAb C.X)

private abbrev verticalA (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₁ q
private abbrev verticalB (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₂ q
private abbrev verticalQ (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₃ q
private abbrev verticalActA := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₁
private abbrev verticalActB := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₂
private abbrev verticalActQ := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₃

private theorem vertical_f_comm (r : 𝓞 K) :
    (verticalActA C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).f =
      (verticalAbRow C hregular hdim x v hx N hN).f ≫
        (verticalActB C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).f r
private theorem vertical_g_comm (r : 𝓞 K) :
    (verticalActB C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).g =
      (verticalAbRow C hregular hdim x v hx N hN).g ≫
        (verticalActQ C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).g r

private def verticalF (q : ℕ) :
    verticalA C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalB C hregular hdim x v hx N hN q :=
  H'mapR (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).f
    (vertical_f_comm C hregular hdim x v hx N hN) q ⊤
private def verticalG (q : ℕ) :
    verticalB C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalQ C hregular hdim x v hx N hN q :=
  H'mapR (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).g
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤
private def verticalDelta :
    verticalQ C hregular hdim x v hx N hN 0 →ₗ[𝓞 K]
      verticalA C hregular hdim x v hx N hN 1 :=
  extConnR (verticalAbRow_exact C hregular hdim x v hx N hN)
    (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤

local notation "A" q:arg => verticalA C hregular hdim x v hx N hN q
local notation "B" q:arg => verticalB C hregular hdim x v hx N hN q
local notation "Q" q:arg => verticalQ C hregular hdim x v hx N hN q
local notation "f" q:arg => verticalF C hregular hdim x v hx N hN q
local notation "g" q:arg => verticalG C hregular hdim x v hx N hN q
local notation "δ" => verticalDelta C hregular hdim x v hx N hN

private theorem vertical_f0_injective : Function.Injective ((f 0)) :=
  H'mapR_f_zero_injective (verticalAbRow_exact C hregular hdim x v hx N hN)
    _ _ (vertical_f_comm C hregular hdim x v hx N hN) ⊤

private theorem vertical_fg_exact (q : ℕ) : Function.Exact (f q) (g q) :=
  LinearMap.exact_iff.mpr (range_H'mapR_f_eq_ker_H'mapR_g
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤).symm
private theorem vertical_gδ_exact : Function.Exact ((g 0)) δ :=
  LinearMap.exact_iff.mpr (range_H'mapR_g_eq_ker_extConnR
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤).symm
private theorem vertical_δf_exact : Function.Exact δ ((f 1)) :=
  LinearMap.exact_iff.mpr (range_extConnR_eq_ker_H'mapR_f
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) ⊤ 0).symm

/-- This is the terminal map B1 -> Q1, not the generally nonsurjective A1 -> B1. -/
private theorem vertical_g1_surjective : Function.Surjective ((g 1)) := by
  letI : Subsingleton (A 2) :=
    ArithCoh.SerreLambda.arithmetic_HR_subsingleton C N hN 2 (by omega)
  rw [← LinearMap.range_eq_top]
  change LinearMap.range (H'mapR _ _ _ _ 1 ⊤) = ⊤
  rw [range_H'mapR_g_eq_ker_extConnR
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 1 ⊤,
    LinearMap.ker_eq_top]
  ext a
  exact Subsingleton.elim _ _

private theorem vertical_Q_finite (q : ℕ) : Finite (Q q) := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
  let p := originalVerticalComponentToResidueField C x v hx
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne C hregular hdim x v hx N hN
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

private abbrev verticalTorA := Submodule.torsion (𝓞 K) (A 1)
private abbrev verticalTorB := Submodule.torsion (𝓞 K) (B 1)
local notation "TA" => verticalTorA C hregular hdim x v hx N hN
local notation "TB" => verticalTorB C hregular hdim x v hx N hN

/-- Finite supported Q0 kills the actual kernel through the original delta. -/
private theorem vertical_kernel_torsion (a : A 1) (ha : (f 1) a = 0) : a ∈ TA := by
  letI := vertical_Q_finite C hregular hdim x v hx N hN 0
  obtain ⟨q, rfl⟩ := (vertical_δf_exact C hregular hdim x v hx N hN a).mp ha
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(Nat.card (Q 0) : 𝓞 K), mem_nonZeroDivisors_of_ne_zero (by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card (Q 0) ≠ 0))⟩, ?_⟩
  change (Nat.card (Q 0) : 𝓞 K) • δ q = 0
  rw [← map_smul, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero', map_zero]

private theorem vertical_torsion_preimage (a : A 1) : (f 1) a ∈ TB ↔ a ∈ TA := by
  constructor
  · intro ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha
    have hz : (f 1) ((r : 𝓞 K) • a) = 0 := by rw [map_smul]; exact hr
    obtain ⟨s, hs⟩ := (Submodule.mem_torsion_iff _).mp
      (vertical_kernel_torsion C hregular hdim x v hx N hN _ hz)
    exact (Submodule.mem_torsion_iff _).mpr ⟨s * r, by
      change ((s : 𝓞 K) * (r : 𝓞 K)) • a = 0
      rw [mul_smul]; exact hs⟩
  · intro ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ha
    change (r : 𝓞 K) • a = 0 at hr
    exact (Submodule.mem_torsion_iff _).mpr ⟨r, by
      change (r : 𝓞 K) • (f 1) a = 0
      rw [← map_smul, hr, map_zero]⟩

private def verticalTorMap : TA →ₗ[𝓞 K] TB :=
  (((f 1)) ∘ₗ (TA).subtype).codRestrict _ (fun a =>
    (vertical_torsion_preimage C hregular hdim x v hx N hN a).mpr a.2)
private def verticalFreeMap : (A 1 ⧸ TA) →ₗ[𝓞 K] (B 1 ⧸ TB) :=
  (TA).mapQ TB ((f 1)) (fun a ha =>
    (vertical_torsion_preimage C hregular hdim x v hx N hN a).mpr ha)
local notation "t" => verticalTorMap C hregular hdim x v hx N hN
local notation "ff" => verticalFreeMap C hregular hdim x v hx N hN

private theorem vertical_free_injective : Function.Injective ff := by
  apply LinearMap.ker_eq_bot.mp
  ext a
  obtain ⟨a, rfl⟩ := (TA).mkQ_surjective a
  change (TB).mkQ ((f 1) a) = 0 ↔ (TA).mkQ a = 0
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    vertical_torsion_preimage C hregular hdim x v hx N hN]

private def verticalIndex0 : ℕ := Nat.card (B 0 ⧸ LinearMap.range ((f 0)))
private def verticalIndex1 : ℕ := Nat.card ((B 1 ⧸ TB) ⧸ LinearMap.range ff)
local notation "I0" => verticalIndex0 C hregular hdim x v hx N hN
local notation "I1" => verticalIndex1 C hregular hdim x v hx N hN

private theorem vertical_Q0_order : Nat.card (Q 0) = I0 * Nat.card (LinearMap.ker ((f 1))) := by
  have h0 : LinearMap.range ((f 0)) = LinearMap.ker ((g 0)) :=
    (LinearMap.exact_iff.mp (vertical_fg_exact C hregular hdim x v hx N hN 0)).symm
  have hδ : LinearMap.ker δ = LinearMap.range ((g 0)) :=
    LinearMap.exact_iff.mp (vertical_gδ_exact C hregular hdim x v hx N hN)
  have h1 : LinearMap.range δ = LinearMap.ker ((f 1)) :=
    (LinearMap.exact_iff.mp (vertical_δf_exact C hregular hdim x v hx N hN)).symm
  have hI : I0 = Nat.card (LinearMap.range ((g 0))) := by
    change Nat.card (B 0 ⧸ LinearMap.range ((f 0))) = _
    rw [h0]
    exact Nat.card_congr ((g 0)).quotKerEquivRange.toEquiv
  have hd := Nat.card_congr (δ).quotKerEquivRange.toEquiv
  rw [h1] at hd
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker δ), hd, hδ, ← hI]

private def verticalTorKernelEquiv : LinearMap.ker t ≃ₗ[𝓞 K] LinearMap.ker ((f 1)) := by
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
    refine ⟨⟨⟨a.val, vertical_kernel_torsion C hregular hdim x v hx N hN a a.2⟩,
      Subtype.ext a.2⟩, ?_⟩
    rfl

/-- The actual torsion image is H intersect TB inside (TB). -/
private theorem vertical_torsion_range :
    (LinearMap.range t).toAddSubgroup =
      (LinearMap.range ((f 1))).toAddSubgroup.comap (TB).toAddSubgroup.subtype := by
  apply @AddSubgroup.ext TB (Submodule.addCommGroup TB).toAddGroup
  intro b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    have ht : a ∈ TA :=
      (vertical_torsion_preimage C hregular hdim x v hx N hN a).mp (ha.symm ▸ b.2)
    exact ⟨⟨a, ht⟩, Subtype.ext ha⟩

/-- Quotienting by TB gives precisely the index of H+TB in full B1. -/
private theorem vertical_free_index : I1 =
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

private theorem vertical_torsion_Q1_order :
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
    Nat.card_congr (verticalTorKernelEquiv C hregular hdim x v hx N hN).toEquiv
  have hA := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker t)
  rw [hquot, hker] at hA
  have hB := (LinearMap.range t).toAddSubgroup.card_mul_index
  have hi : (LinearMap.range t).toAddSubgroup.index = H.relIndex U :=
    congrArg AddSubgroup.index (vertical_torsion_range C hregular hdim x v hx N hN)
  rw [hi] at hB
  have hQ : Nat.card (Q 1) = H.index := by
    have hg : LinearMap.ker ((g 1)) = LinearMap.range ((f 1)) :=
      LinearMap.exact_iff.mp (vertical_fg_exact C hregular hdim x v hx N hN 1)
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
      (vertical_g1_surjective C hregular hdim x v hx N hN)
    have e := Nat.card_congr eg.toEquiv
    rw [hg] at e
    exact e.symm
  have hchain : H.relIndex U * I1 = H.index := by
    rw [vertical_free_index C hregular hdim x v hx N hN]
    have h := AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ U from le_sup_left)
    rw [AddSubgroup.relIndex_sup_left] at h
    exact h
  change Nat.card (LinearMap.range t) * H.relIndex U = Nat.card TB at hB
  rw [hA, hQ, ← hchain, ← hB]
  ring

/-- Actual vertical finite-index cancellation, retaining the original Q1.
Indices refer to the actual H0 cokernel and actual free-H1 cokernel. -/
private theorem vertical_finite_index_identity :
    I0 * Nat.card TA * Nat.card (Q 1) =
      I1 * Nat.card TB * Nat.card (Q 0) := by
  rw [mul_assoc, vertical_torsion_Q1_order C hregular hdim x v hx N hN,
    vertical_Q0_order C hregular hdim x v hx N hN]
  ring

/-- Coherent H0 coordinates use the UPPER realization composed with the
original f0 for the lower image. Faithfulness is the usual lattice embedding
property; no determinant, index, norm, or chi equality is a premise. -/
private theorem vertical_index0_embedded
    {V : Type*} [AddCommGroup V] [Module ℤ V]
    (j : B 0 →ₗ[ℤ] V) (hj : Function.Injective j) :
    (LinearMap.range (j.comp (((f 0)).restrictScalars ℤ))).toAddSubgroup.relIndex
      (LinearMap.range j).toAddSubgroup = I0 := by
  have ht : ((⊤ : Submodule ℤ (B 0)).map j).toAddSubgroup =
      (LinearMap.range j).toAddSubgroup := by rw [Submodule.map_top]
  rw [LinearMap.range_comp, ← ht,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hj,
    Submodule.top_toAddSubgroup, AddSubgroup.relIndex_top_right]
  rfl

/-- The same coherent-image readback on the original H1 MODULO torsion.
The full H1 torsion remains in vertical_finite_index_identity separately. -/
private theorem vertical_index1_embedded
    {V : Type*} [AddCommGroup V] [Module ℤ V]
    (j : (B 1 ⧸ TB) →ₗ[ℤ] V) (hj : Function.Injective j) :
    (LinearMap.range (j.comp ((ff).restrictScalars ℤ))).toAddSubgroup.relIndex
      (LinearMap.range j).toAddSubgroup = I1 := by
  have ht : ((⊤ : Submodule ℤ (B 1 ⧸ TB)).map j).toAddSubgroup =
      (LinearMap.range j).toAddSubgroup := by rw [Submodule.map_top]
  rw [LinearMap.range_comp, ← ht,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hj,
    Submodule.top_toAddSubgroup, AddSubgroup.relIndex_top_right]
  rfl

/-- Literal coherent-image form consumed by the vertical Haar ratio.
The Q1 factor is retained with the checked mathematical orientation. -/
private theorem vertical_embedded_finite_index_identity
    {V0 V1 : Type*} [AddCommGroup V0] [Module ℤ V0]
    [AddCommGroup V1] [Module ℤ V1]
    (j0 : B 0 →ₗ[ℤ] V0) (hj0 : Function.Injective j0)
    (j1 : (B 1 ⧸ TB) →ₗ[ℤ] V1) (hj1 : Function.Injective j1) :
    (LinearMap.range (j0.comp (((f 0)).restrictScalars ℤ))).toAddSubgroup.relIndex
        (LinearMap.range j0).toAddSubgroup * Nat.card TA * Nat.card (Q 1) =
      (LinearMap.range (j1.comp ((ff).restrictScalars ℤ))).toAddSubgroup.relIndex
        (LinearMap.range j1).toAddSubgroup * Nat.card TB * Nat.card (Q 0) := by
  rw [vertical_index0_embedded C hregular hdim x v hx N hN j0 hj0,
    vertical_index1_embedded C hregular hdim x v hx N hN j1 hj1]
  exact vertical_finite_index_identity C hregular hdim x v hx N hN

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut found := 0
  for (name, _) in env.constants.toList do
    if name.toString.endsWith ".vertical_Q_finite" ||
        name.toString.endsWith ".vertical_finite_index_identity" ||
        name.toString.endsWith ".vertical_embedded_finite_index_identity" then
      found := found + 1
      let axioms ← Lean.collectAxioms name
      logInfo m!"{name}: {axioms}"
      unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
        throwError "Unexpected axiom in {name}: {axioms}"
  unless found == 3 do
    throwError "Expected three literal vertical finite-index declarations, found {found}"
