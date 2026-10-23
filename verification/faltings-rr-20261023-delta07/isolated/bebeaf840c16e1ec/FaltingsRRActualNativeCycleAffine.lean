import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeLocalRankOne
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Flat.TorsionFree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! PRIVATE actual horizontal closure finite/flat/Cartier field binding. 
This is an exact-carrier extraction from FaltingsRRActualPrimeGeometry.lean,
not a new geometric framework, supplied decomposition, or final RR claim.
It consumes only the accepted actual vertical geometry cut. No compiler has
been run for this file. The checked signed decomposition is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrime"
  err.flush


private abbrev actualRRPrime :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeClosureIdeal"
  err.flush


/-- The actual reduced closed prime closure, on the original surface. -/
private def actualRRPrimeClosureIdeal (p : actualRRPrime C) :
    C.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure ({p.1} : Set C.X))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeClosure"
  err.flush


private abbrev actualRRPrimeClosure (p : actualRRPrime C) : Scheme :=
  (actualRRPrimeClosureIdeal C p).subscheme

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeImmersion"
  err.flush


private def actualRRPrimeImmersion (p : actualRRPrime C) :
    actualRRPrimeClosure C p ⟶ C.X :=
  (actualRRPrimeClosureIdeal C p).subschemeι

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeImmersion_isClosedImmersion"
  err.flush


private theorem actualRRPrimeImmersion_isClosedImmersion (p : actualRRPrime C) :
    IsClosedImmersion (actualRRPrimeImmersion C p) := by
  change IsClosedImmersion (actualRRPrimeClosureIdeal C p).subschemeι
  infer_instance

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeClosureToBase_isProper"
  err.flush


private theorem actualRRPrimeClosureToBase_isProper (p : actualRRPrime C) :
    IsProper (actualRRPrimeImmersion C p ≫ C.f) := by
  letI := actualRRPrimeImmersion_isClosedImmersion C p
  letI := C.proper
  infer_instance

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeImmersion_kernel"
  err.flush


private theorem actualRRPrimeImmersion_kernel (p : actualRRPrime C) :
    (actualRRPrimeImmersion C p).ker = actualRRPrimeClosureIdeal C p :=
  Scheme.IdealSheafData.ker_subschemeι _

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeImmersion_range"
  err.flush


private theorem actualRRPrimeImmersion_range (p : actualRRPrime C) :
    Set.range (actualRRPrimeImmersion C p) = closure ({p.1} : Set C.X) := by
  rw [actualRRPrimeImmersion, Scheme.IdealSheafData.range_subschemeι]
  rfl

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRVerticalPlace"
  err.flush


/-- A vertical prime's finite base place is extracted from its actual image.
The caller does not supply a possibly unrelated place or image equation. -/
private def actualRRVerticalPlace (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨(C.f p.1).asIdeal, (C.f p.1).isPrime, hp⟩

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRVerticalPlace_image"
  err.flush


private theorem actualRRVerticalPlace_image (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :
    C.f p.1 = originalFiniteBasePrime (actualRRVerticalPlace C p hp) := by
  apply PrimeSpectrum.ext
  rfl

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeClosureIdeal_eq_verticalKernel"
  err.flush


/-- Exact scheme-theoretic vertical-prime identification, not merely equality
of ranges. Mathlib map_vanishingIdeal supplies the original radical ideal. -/
private theorem actualRRPrimeClosureIdeal_eq_verticalKernel
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    actualRRPrimeClosureIdeal C p =
      (originalVerticalComponentImmersion C p
        (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)).ker := by
  let v := actualRRVerticalPlace C p hp
  let hx := actualRRVerticalPlace_image C p hp
  let j := C.f.fiberι (originalFiniteBasePrime v)
  have himage : j '' (originalVerticalComponentSupport C p v hx :
      Set (C.f.fiber (originalFiniteBasePrime v))) = closure ({p.1} : Set C.X) := by
    calc
      _ = Set.range (originalVerticalComponentImmersion C p v hx) := by
        change j '' _ = Set.range
          (j ∘ (originalVerticalComponentIdeal C p v hx).subschemeι)
        rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι]
        rfl
      _ = _ := originalVerticalComponentImmersion_range C p v hx
  change actualRRPrimeClosureIdeal C p =
    (originalVerticalComponentImmersion C p v hx).ker
  rw [originalVerticalComponentImmersion_kernel, originalVerticalComponentIdeal,
    Scheme.IdealSheafData.map_vanishingIdeal]
  unfold actualRRPrimeClosureIdeal
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply TopologicalSpace.Closeds.ext
  change closure ({p.1} : Set C.X) = closure (j '' _)
  rw [himage, closure_closure]

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRHorizontalPrime_isFinite"
  err.flush



/-- The literal codimension-one closure is finite over the arithmetic base
when its original generic point is horizontal. Only the SAME surface bound
used by native Cartier is supplied; no finite-fibre or flatness premise. -/
private theorem actualRRHorizontalPrime_isFinite
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal = ⊥) :
    IsFinite (actualRRPrimeImmersion C p ≫ C.f) := by
  let i := actualRRPrimeImmersion C p
  let g := i ≫ C.f
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  letI : IsProper g := actualRRPrimeClosureToBase_isProper C p
  -- Height one supplies a STRICT original generalization t of p.
  have hgen : ∃ t : C.X, t ⤳ p.1 ∧ t ≠ p.1 := by
    obtain ⟨q, r, hqr⟩ : ∃ q r : PrimeSpectrum (C.X.presheaf.stalk p.1), q < r :=
      Order.krullDim_pos_iff.mp (by
        change 0 < ringKrullDim (C.X.presheaf.stalk p.1)
        rw [p.2]
        norm_num)
    let j := C.X.fromSpecStalk p.1
    let m := IsLocalRing.closedPoint (C.X.presheaf.stalk p.1)
    have hqm : q < m := lt_of_lt_of_le hqr
      ((PrimeSpectrum.le_iff_specializes _ _).mpr (IsLocalRing.specializes_closedPoint r))
    refine ⟨j q, ?_, ?_⟩
    · simpa only [j, m, Scheme.fromSpecStalk_closedPoint] using
        ((PrimeSpectrum.le_iff_specializes _ _).mp hqm.le).map j.continuous
    · intro heq
      apply hqm.ne
      apply j.isEmbedding.injective
      simpa only [j, m, Scheme.fromSpecStalk_closedPoint] using heq
  obtain ⟨t, htp, htpne⟩ := hgen
  have htbase : C.f t = C.f p.1 := by
    apply PrimeSpectrum.ext
    have hle : (C.f t).asIdeal ≤ (C.f p.1).asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (htp.map C.f.continuous)
    rw [hp] at hle ⊢
    exact le_antisymm hle bot_le
  -- In the generic fibre, a further strict specialization of p would give
  -- the forbidden length-two chain t,p,y in the ACTUAL fibre of C.f.
  have hgeneric : ∀ y : C.X, p.1 ⤳ y → (C.f y).asIdeal = ⊥ → y = p.1 := by
    intro y hpy hybase
    by_contra hyne
    let b := C.f p.1
    have hyb : C.f y = b := PrimeSpectrum.ext (hybase.trans hp.symm)
    let tf : C.f.fiber b := (C.f.fiberHomeo b).symm ⟨t, htbase⟩
    let pf : C.f.fiber b := (C.f.fiberHomeo b).symm ⟨p.1, rfl⟩
    let yf : C.f.fiber b := (C.f.fiberHomeo b).symm ⟨y, hyb⟩
    let j := C.f.fiberι b
    have ht : j tf = t := C.f.fiberι_fiberHomeo_symm b ⟨t, htbase⟩
    have hpp : j pf = p.1 := C.f.fiberι_fiberHomeo_symm b ⟨p.1, rfl⟩
    have hy : j yf = y := C.f.fiberι_fiberHomeo_symm b ⟨y, hyb⟩
    letI : PartialOrder (C.f.fiber b) := specializationOrder _
    have hyp : yf < pf := by
      apply lt_of_le_of_ne
      · change pf ⤳ yf
        apply j.isEmbedding.isInducing.specializes_iff.mp
        simpa only [hpp, hy] using hpy
      · intro heq
        apply hyne
        simpa only [hy, hpp] using congrArg j heq
    have hpt : pf < tf := by
      apply lt_of_le_of_ne
      · change tf ⤳ pf
        apply j.isEmbedding.isInducing.specializes_iff.mp
        simpa only [ht, hpp] using htp
      · intro heq
        apply htpne
        simpa only [ht, hpp] using (congrArg j heq).symm
    let chain : LTSeries (C.f.fiber b) :=
      ⟨2, ![yf, pf, tf], by
        intro n
        fin_cases n
        · simpa using hyp
        · simpa using hpt⟩
    have hlength := Order.LTSeries.length_le_krullDim chain
    have hd : Order.krullDim (C.f.fiber b) = 1 :=
      (Order.krullDim_eq_of_orderIso
        (irreducibleSetEquivPoints (α := C.f.fiber b))).symm.trans (C.relDimOne b)
    change (2 : WithBot ℕ∞) ≤ Order.krullDim (C.f.fiber b) at hlength
    rw [hd] at hlength
    norm_num at hlength
  -- In a nongeneric fibre, a strict y -> z in closure(p) gives the four
  -- ORIGINAL points t,p,y,z in Spec(O_X,z), contradicting dim(O_X,z) ≤ 2.
  have hsame : ∀ y z : C.X, p.1 ⤳ y → y ⤳ z → C.f y = C.f z → y = z := by
    intro y z hpy hyz hyzbase
    by_cases hybase : (C.f y).asIdeal = ⊥
    · have hy := hgeneric y hpy hybase
      have hz := hgeneric z (hpy.trans hyz) (by rw [← hyzbase]; exact hybase)
      exact hy.trans hz.symm
    · by_contra hyzne
      have hpyne : p.1 ≠ y := by
        intro heq
        apply hybase
        rw [← heq]
        exact hp
      let j := C.X.fromSpecStalk z
      obtain ⟨qt, hqt⟩ : ∃ q : PrimeSpectrum (C.X.presheaf.stalk z), j q = t := by
        change t ∈ Set.range j
        rw [Scheme.range_fromSpecStalk]
        exact htp.trans (hpy.trans hyz)
      obtain ⟨qp, hqp⟩ : ∃ q : PrimeSpectrum (C.X.presheaf.stalk z), j q = p.1 := by
        change p.1 ∈ Set.range j
        rw [Scheme.range_fromSpecStalk]
        exact hpy.trans hyz
      obtain ⟨qy, hqy⟩ : ∃ q : PrimeSpectrum (C.X.presheaf.stalk z), j q = y := by
        change y ∈ Set.range j
        rw [Scheme.range_fromSpecStalk]
        exact hyz
      let qz := IsLocalRing.closedPoint (C.X.presheaf.stalk z)
      have hqz : j qz = z := Scheme.fromSpecStalk_closedPoint
      have hlt : ∀ a b : PrimeSpectrum (C.X.presheaf.stalk z),
          j a ⤳ j b → j a ≠ j b → a < b := by
        intro a b hab hne
        apply lt_of_le_of_ne
        · exact (PrimeSpectrum.le_iff_specializes _ _).mpr
            (j.isEmbedding.isInducing.specializes_iff.mp hab)
        · exact fun heq => hne (congrArg j heq)
      have h01 : qt < qp := hlt qt qp (by simpa only [hqt, hqp] using htp)
        (by simpa only [hqt, hqp] using htpne)
      have h12 : qp < qy := hlt qp qy (by simpa only [hqp, hqy] using hpy)
        (by simpa only [hqp, hqy] using hpyne)
      have h23 : qy < qz := hlt qy qz (by simpa only [hqy, hqz] using hyz)
        (by simpa only [hqy, hqz] using hyzne)
      let chain : LTSeries (PrimeSpectrum (C.X.presheaf.stalk z)) :=
        ⟨3, ![qt, qp, qy, qz], by
          intro n
          fin_cases n
          · simpa using h01
          · simpa using h12
          · simpa using h23⟩
      have hlength := Order.LTSeries.length_le_krullDim chain
      change (3 : WithBot ℕ∞) ≤ ringKrullDim (C.X.presheaf.stalk z) at hlength
      have hbad := hlength.trans (hdim z)
      norm_num at hbad
  -- Apply those point equalities to the literal closure fibre, not an
  -- arbitrary finite point set or a separately postulated divisor.
  letI : LocallyQuasiFinite g :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr (by
      intro b
      have hno : ∀ x y : g.fiber b, x ⤳ y → x = y := by
        intro x y hxy
        let j := g.fiberι b ≫ i
        have hpx : p.1 ⤳ j x := by
          apply specializes_iff_mem_closure.mpr
          rw [← actualRRPrimeImmersion_range C p]
          exact ⟨g.fiberι b x, rfl⟩
        have hbase : C.f (j x) = C.f (j y) := by
          change g (g.fiberι b x) = g (g.fiberι b y)
          exact (g.fiberHomeo b x).2.trans (g.fiberHomeo b y).2.symm
        have heq : j x = j y := hsame _ _ hpx (hxy.map j.continuous) hbase
        apply (g.fiberι b).isEmbedding.injective
        apply i.isEmbedding.injective
        exact heq
      have hzero : topologicalKrullDim (g.fiber b) ≤ 0 := by
        letI : PartialOrder (g.fiber b) := specializationOrder _
        change Order.krullDim (TopologicalSpace.IrreducibleCloseds (g.fiber b)) ≤ 0
        rw [Order.krullDim_eq_of_orderIso
          (irreducibleSetEquivPoints (α := g.fiber b))]
        apply Order.krullDim_nonpos_iff_forall_isMax.mpr
        intro x y hxy
        exact le_of_eq (hno y x hxy)
      letI : LocallyOfFiniteType (g.fiberToSpecResidueField b) := by
        change LocallyOfFiniteType (pullback.snd g _)
        infer_instance
      letI : IsLocallyNoetherian (g.fiber b) :=
        LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField b)
      letI : IsLocallyArtinian (g.fiber b) :=
        IsLocallyArtinian.of_topologicalKrullDim_le_zero hzero
      simpa only [Set.image_univ, g.range_fiberι b] using
        (isDiscrete_univ_iff.mpr (inferInstance : DiscreteTopology (g.fiber b))).image
          (g.fiberι b).isEmbedding)
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

#print axioms actualRRHorizontalPrime_isFinite

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeImmersion_kernel_idealOn"
  err.flush


/-- The actual closure ideal on any affine containing p is p's own prime. -/
private theorem actualRRPrimeImmersion_kernel_idealOn (p : actualRRPrime C)
    (U : C.X.Opens) (hU : IsAffineOpen U) (hpU : p.1 ∈ U) :
    (actualRRPrimeImmersion C p).ker.ideal ⟨U,hU⟩ =
      (hU.primeIdealOf ⟨p.1,hpU⟩).asIdeal := by
  rw [actualRRPrimeImmersion_kernel]
  change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure {p.1}) = _
  have heq : hU.fromSpec ⁻¹' ({p.1} : Set C.X) =
      {hU.primeIdealOf ⟨p.1,hpU⟩} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hq
      apply hU.fromSpec.isOpenEmbedding.injective
      exact hq.trans (hU.fromSpec_primeIdealOf ⟨p.1,hpU⟩).symm
    · intro hq
      exact (congrArg hU.fromSpec hq).trans (hU.fromSpec_primeIdealOf ⟨p.1,hpU⟩)
  rw [hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    hU.fromSpec.continuous, heq, PrimeSpectrum.vanishingIdeal_closure,
    PrimeSpectrum.vanishingIdeal_singleton]

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrime_stalkKernel_prime_height"
  err.flush


/-- Bind the accepted affine height and actual stalk-kernel localization to
this same literal prime closure, with no vertical place or replacement ideal. -/
private theorem actualRRPrime_stalkKernel_prime_height (p : actualRRPrime C)
    (z : actualRRPrimeClosure C p) :
    (RingHom.ker ((actualRRPrimeImmersion C p).stalkMap z).hom).IsPrime ∧
    (RingHom.ker ((actualRRPrimeImmersion C p).stalkMap z).hom).height = 1 := by
  let i := actualRRPrimeImmersion C p
  letI := actualRRPrimeImmersion_isClosedImmersion C p
  have hpz : p.1 ⤳ i z := by
    apply specializes_iff_mem_closure.mpr
    rw [← actualRRPrimeImmersion_range C p]
    exact ⟨z,rfl⟩
  obtain ⟨U,hU,hzU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show i z ∈ (⊤ : C.X.Opens) from trivial)
  have hpU : p.1 ∈ U := hpz.mem_open U.2 hzU
  let P := (hU.primeIdealOf ⟨p.1,hpU⟩).asIdeal
  let Q := (hU.primeIdealOf ⟨i z,hzU⟩).asIdeal
  have hPQ : P ≤ Q := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    apply hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using hpz
  letI := C.X.presheaf.algebra_section_stalk ⟨i z,hzU⟩
  letI := hU.isLocalization_stalk ⟨i z,hzU⟩
  have hk : RingHom.ker (i.stalkMap z).hom =
      P.map (algebraMap Γ(C.X,U) (C.X.presheaf.stalk (i z))) := by
    rw [closedImmersion_stalkMap_kernel_idealOn_affineOpen i U hU z hzU]
    rw [actualRRPrimeImmersion_kernel_idealOn C p U hU hpU]
    rfl
  change (RingHom.ker (i.stalkMap z).hom).IsPrime ∧ _
  rw [hk]
  refine ⟨Ideal.isPrime_map_of_isLocalizationAtPrime Q hPQ, ?_⟩
  have hd : Disjoint (Q.primeCompl : Set Γ(C.X,U)) (P : Set Γ(C.X,U)) := by
    simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hPQ]
  rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hd]
  exact originalHeightOne_affinePrime_height C p U hU hpU

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeClosure_isIntegral"
  err.flush


/-- Reducedness and integrality belong to the literal closure, derived from
its actual prime stalk kernels and its exact irreducible closed support. -/
private theorem actualRRPrimeClosure_isIntegral (p : actualRRPrime C) :
    IsIntegral (actualRRPrimeClosure C p) := by
  let D := actualRRPrimeClosure C p
  let i := actualRRPrimeImmersion C p
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  have hdomain : ∀ z : D, IsDomain (D.presheaf.stalk z) := by
    intro z
    letI := (actualRRPrime_stalkKernel_prime_height C p z).1
    let e := (i.stalkMap z).hom.quotientKerEquivOfSurjective (i.stalkMap_surjective z)
    exact e.symm.toMulEquiv.isDomain _
  letI : ∀ z : D, _root_.IsReduced (D.presheaf.stalk z) := fun z => by
    letI := hdomain z
    infer_instance
  letI : IsReduced D := isReduced_of_isReduced_stalk D
  have hrange : IsIrreducible (Set.range i) := by
    rw [actualRRPrimeImmersion_range C p]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace (Set.range i) := Subtype.irreducibleSpace hrange
  letI : IrreducibleSpace D := i.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced D

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRHorizontalPrime_flat"
  err.flush


/-- Actual horizontal closure flatness from its constructed finite map,
its actual integral structure and its original generic base image. -/
private theorem actualRRHorizontalPrime_flat
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal = ⊥) :
    Flat (actualRRPrimeImmersion C p ≫ C.f) := by
  let D := actualRRPrimeClosure C p
  let i := actualRRPrimeImmersion C p
  let g := i ≫ C.f
  letI : IsIntegral D := actualRRPrimeClosure_isIntegral C p
  letI : IsFinite g := actualRRHorizontalPrime_isFinite C hdim p hp
  letI : IsAffine D := isAffine_of_isAffineHom g
  have hpRange : p.1 ∈ Set.range i := by
    rw [actualRRPrimeImmersion_range C p]
    exact subset_closure (by simp)
  obtain ⟨pD,hpD⟩ := hpRange
  letI : IsDominant g := by
    constructor
    intro b
    have hpb : C.f p.1 ⤳ b := (PrimeSpectrum.le_iff_specializes _ _).mp (by
      change (C.f p.1).asIdeal ≤ b.asIdeal
      rw [hp]
      exact bot_le)
    apply closure_mono _ (specializes_iff_mem_closure.mp hpb)
    intro q hq
    have hq' : q = C.f p.1 := Set.mem_singleton_iff.mp hq
    subst q
    exact ⟨pD, by change C.f (i pD) = C.f p.1; rw [hpD]⟩
  letI : IsSchemeTheoreticallyDominant g :=
    IsSchemeTheoreticallyDominant.of_isDominant g
  let e := Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))
  let φ : 𝓞 K →+* Γ(D,⊤) := g.appTop.hom.comp e.inv.hom
  have hφ : Function.Injective φ :=
    (g.app_injective ⊤).comp e.symm.commRingCatIsoToRingEquiv.injective
  have hflat : φ.Flat := by
    letI : Algebra (𝓞 K) Γ(D,⊤) := φ.toAlgebra
    letI : Module.IsTorsionFree (𝓞 K) Γ(D,⊤) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr hφ
    change Module.Flat (𝓞 K) Γ(D,⊤)
    infer_instance
  apply (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr
  exact (RingHom.Flat.respectsIso.cancel_left_isIso e.inv g.appTop).mp hflat

#print axioms actualRRPrime_stalkKernel_prime_height
#print axioms actualRRPrimeClosure_isIntegral
#print axioms actualRRHorizontalPrime_flat

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeIdeal_basicOpenLineFrame"
  err.flush


/-- Apply the accepted actual affine-tilde and principal-frame descent to
THIS closure's original immersion ideal; no replacement line is chosen. -/
private def actualRRPrimeIdeal_basicOpenLineFrame
    (p : actualRRPrime C) (U : C.X.Opens) (hU : IsAffineOpen U)
    (r : Γ(C.X,U))
    (b : Module.Basis Unit (Localization (.powers r))
      (LocalizedModule (.powers r) Γ(immersionIdealSheaf (actualRRPrimeImmersion C p),U))) :
    (immersionIdealSheaf (actualRRPrimeImmersion C p)).restrict (C.X.basicOpen r).ι ≅
      SheafOfModules.unit (C.X.basicOpen r).toScheme.ringCatSheaf := by
  let i := actualRRPrimeImmersion C p
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  letI : (immersionIdealSheaf i).IsQuasicoherent :=
    immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion i
  let R := Γ(C.X,U)
  let A := Localization (.powers r)
  let M : ModuleCat R := ModuleCat.of R Γ(immersionIdealSheaf i,U)
  let e : (immersionIdealSheaf i).restrict hU.fromSpec ≅ tilde M :=
    idealAffineTildeIso i U hU ≪≫
      (tilde.functor R).mapIso (immersionIdealSectionsIso i U).symm
  exact originalAffinePrincipalLocalization_descentLineFrame C.X
    (immersionIdealSheaf i) U hU r
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R A)))).mapIso e ≪≫
      ArithCoh.Archimedean.principalTildeBasisFrame (CommRingCat.of R) M r
        (b.reindex unitEquivFinOne) ≪≫ freeOneIso (Spec (CommRingCat.of A)).ringCatSheaf)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeIdeal_locallyRankOne"
  err.flush


/-- The fixed regular integral surface supplies the Cartier field for the
same original prime closure, horizontal or vertical. All local algebra,
localization, finite-presentation spreading and frame descent are existing
accepted producers applied to this actual ideal. -/
private theorem actualRRPrimeIdeal_locallyRankOne [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : actualRRPrime C) :
    LocallyRankOne (immersionIdealSheaf (actualRRPrimeImmersion C p)) := by
  let i := actualRRPrimeImmersion C p
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  letI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  intro y
  by_cases hy : y ∈ closure ({p.1} : Set C.X)
  · have hyRange : y ∈ Set.range i := by
      rw [actualRRPrimeImmersion_range C p]
      exact hy
    obtain ⟨z,hz⟩ := hyRange
    subst y
    obtain ⟨U,hU,hzU,_⟩ := exists_isAffineOpen_mem_and_subset
      (show i z ∈ (⊤ : C.X.Opens) from trivial)
    obtain ⟨hprime,hheight⟩ := actualRRPrime_stalkKernel_prime_height C p z
    letI := hprime
    obtain ⟨t, ht, ht0, _⟩ :=
      local_heightOne_regularGenerator_of_regular_dim_le_two
        (hregular (i z)) (hdim (i z)) (RingHom.ker (i.stalkMap z).hom) hheight
    have hb : Nonempty (Module.Basis Unit (C.X.presheaf.stalk (i z))
        (RingHom.ker (i.stalkMap z).hom)) := by
      rw [ht]
      exact ⟨Ideal.basisSpanSingleton (Module.Basis.singleton Unit _) ht0⟩
    obtain ⟨b⟩ := hb
    letI := C.X.presheaf.algebra_section_stalk ⟨i z,hzU⟩
    letI := hU.isLocalization_stalk ⟨i z,hzU⟩
    let S := (hU.primeIdealOf ⟨i z,hzU⟩).asIdeal.primeCompl
    let f := immersionIdealSectionsToNativeStalkKernel i U hU z hzU
    letI : IsLocalizedModule S f :=
      immersionIdealSectionsToNativeStalkKernel_isLocalizedModule i U hU z hzU
    letI : Module.FinitePresentation Γ(C.X,U) Γ(immersionIdealSheaf i,U) :=
      immersionIdealSections_finitePresentation i U hU
    obtain ⟨r, hr, b', _⟩ :=
      Module.FinitePresentation.exists_basis_localizedModule_powers
        S f (C.X.presheaf.stalk (i z)) b
    have hpoint : i z ∈ C.X.basicOpen r := by
      have hmem : hU.primeIdealOf ⟨i z,hzU⟩ ∈ PrimeSpectrum.basicOpen r :=
        (PrimeSpectrum.mem_basicOpen r _).mpr hr
      rw [← hU.fromSpec_preimage_basicOpen r] at hmem
      change hU.fromSpec (hU.primeIdealOf ⟨i z,hzU⟩) ∈ C.X.basicOpen r at hmem
      simpa only [hU.fromSpec_primeIdealOf] using hmem
    exact ⟨C.X.basicOpen r,hpoint,⟨actualRRPrimeIdeal_basicOpenLineFrame C p U hU r b'⟩⟩
  · let W : C.X.Opens := ⟨(closure ({p.1} : Set C.X))ᶜ,isClosed_closure.isOpen_compl⟩
    obtain ⟨U,hU,hyU,hUW⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ W from hy)
    have htop : i.ker.ideal ⟨U,hU⟩ = ⊤ := by
      rw [actualRRPrimeImmersion_kernel]
      change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure ({p.1} : Set C.X)) = ⊤
      have hEmpty : hU.fromSpec ⁻¹' closure ({p.1} : Set C.X) = ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hq
        have hqU : hU.fromSpec q ∈ U := by
          change hU.fromSpec q ∈ (U : Set C.X)
          rw [← hU.range_fromSpec]
          exact ⟨q,rfl⟩
        exact (hUW hqU) hq
      rw [hEmpty,PrimeSpectrum.vanishingIdeal_empty]
    have hkernel : RingHom.ker (i.app U).hom = ⊤ := by
      simpa only [Scheme.Hom.ker_apply] using htop
    let R := Γ(C.X,U)
    let bKernel : Module.Basis Unit R (RingHom.ker (i.app U).hom) := by
      rw [hkernel]
      exact (Module.Basis.singleton Unit R).map
        (Submodule.topEquiv : (⊤ : Submodule R R) ≃ₗ[R] R).symm
    let bSections : Module.Basis Unit R Γ(immersionIdealSheaf i,U) :=
      bKernel.map (immersionIdealSectionsIso i U).toLinearEquiv.symm
    let bLocalized : Module.Basis Unit (Localization (.powers (1 : R)))
        (LocalizedModule (.powers (1 : R)) Γ(immersionIdealSheaf i,U)) :=
      bSections.ofIsLocalizedModule (Localization (.powers (1 : R)))
        (.powers (1 : R))
        (LocalizedModule.mkLinearMap (.powers (1 : R)) Γ(immersionIdealSheaf i,U))
    refine ⟨C.X.basicOpen (1 : R),?_,⟨?_⟩⟩
    · simpa only [Scheme.basicOpen_one] using hyU
    · exact actualRRPrimeIdeal_basicOpenLineFrame C p U hU 1 bLocalized

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRHorizontalCartier"
  err.flush


/-- Literal final horizontal divisor argument, with every finite/flat/Cartier
field constructed for the very closure indexed by the checked decomposition.
This is not the terminal RR theorem, an assumed E, or an alternate carrier. -/
private def actualRRHorizontalCartier [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal = ⊥) :
    ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f where
  D := actualRRPrimeClosure C p
  ι := actualRRPrimeImmersion C p
  isClosedImmersion := actualRRPrimeImmersion_isClosedImmersion C p
  isFinite := actualRRHorizontalPrime_isFinite C hdim p hp
  flat := actualRRHorizontalPrime_flat C hdim p hp
  cartier := actualRRPrimeIdeal_locallyRankOne C hregular hdim p

#print axioms actualRRPrimeIdeal_locallyRankOne
#print axioms actualRRHorizontalCartier

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeMeeting"
  err.flush



/-- The scheme-theoretic meeting of the TWO LITERAL original prime closures. -/
private abbrev actualRRPrimeMeeting (p q : actualRRPrime C) : Scheme :=
  pullback (actualRRPrimeImmersion C p) (actualRRPrimeImmersion C q)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeMeetingImmersion"
  err.flush


private def actualRRPrimeMeetingImmersion (p q : actualRRPrime C) :
    actualRRPrimeMeeting C p q ⟶ C.X :=
  pullback.fst (actualRRPrimeImmersion C p) (actualRRPrimeImmersion C q) ≫
    actualRRPrimeImmersion C p

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRPrimeMeeting_isClosedImmersion"
  err.flush


private theorem actualRRPrimeMeeting_isClosedImmersion (p q : actualRRPrime C) :
    IsClosedImmersion (actualRRPrimeMeetingImmersion C p q) := by
  letI := actualRRPrimeImmersion_isClosedImmersion C p
  letI := actualRRPrimeImmersion_isClosedImmersion C q
  unfold actualRRPrimeMeetingImmersion
  infer_instance

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRDistinctPrimeMeeting_zeroDim"
  err.flush


/-- Distinct height-one original primes meet only in dimension zero.
The SAME checked stalk-chain argument is applied to this actual pullback;
no finite intersection, proper-meeting or Cartier equation is a premise. -/
private theorem actualRRDistinctPrimeMeeting_zeroDim
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : actualRRPrime C) (hpq : p ≠ q) :
    topologicalKrullDim (actualRRPrimeMeeting C p q) ≤ 0 := by
  let i := actualRRPrimeMeetingImmersion C p q
  letI : IsClosedImmersion i := actualRRPrimeMeeting_isClosedImmersion C p q
  -- Exactly the height-one strict-generalization proof used in the checked
  -- horizontal finite boundary, now applied to p and q themselves.
  have hgen : ∀ r : actualRRPrime C, ∃ t : C.X, t ⤳ r.1 ∧ t ≠ r.1 := by
    intro r
    obtain ⟨a, b, hab⟩ : ∃ a b : PrimeSpectrum (C.X.presheaf.stalk r.1), a < b :=
      Order.krullDim_pos_iff.mp (by
        change 0 < ringKrullDim (C.X.presheaf.stalk r.1)
        rw [r.2]
        norm_num)
    let j := C.X.fromSpecStalk r.1
    let m := IsLocalRing.closedPoint (C.X.presheaf.stalk r.1)
    have ham : a < m := lt_of_lt_of_le hab
      ((PrimeSpectrum.le_iff_specializes _ _).mpr (IsLocalRing.specializes_closedPoint b))
    refine ⟨j a, ?_, ?_⟩
    · simpa only [j, m, Scheme.fromSpecStalk_closedPoint] using
        ((PrimeSpectrum.le_iff_specializes _ _).mp ham.le).map j.continuous
    · intro heq
      apply ham.ne
      apply j.isEmbedding.injective
      simpa only [j, m, Scheme.fromSpecStalk_closedPoint] using heq
  -- Distinct points of height one cannot specialize to one another: the
  -- local height of the target would already contain a length-two chain.
  have hincomparable : ¬ q.1 ⤳ p.1 := by
    intro hqp
    obtain ⟨t, htq, htqne⟩ := hgen q
    let j := C.X.fromSpecStalk p.1
    obtain ⟨qt, hqt⟩ : ∃ a : PrimeSpectrum (C.X.presheaf.stalk p.1), j a = t := by
      change t ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact htq.trans hqp
    obtain ⟨qq, hqq⟩ : ∃ a : PrimeSpectrum (C.X.presheaf.stalk p.1), j a = q.1 := by
      change q.1 ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact hqp
    let qp := IsLocalRing.closedPoint (C.X.presheaf.stalk p.1)
    have hqp' : j qp = p.1 := Scheme.fromSpecStalk_closedPoint
    have hlt : ∀ a b : PrimeSpectrum (C.X.presheaf.stalk p.1),
        j a ⤳ j b → j a ≠ j b → a < b := by
      intro a b hab hne
      apply lt_of_le_of_ne
      · exact (PrimeSpectrum.le_iff_specializes _ _).mpr
          (j.isEmbedding.isInducing.specializes_iff.mp hab)
      · exact fun heq => hne (congrArg j heq)
    have h01 : qt < qq := hlt qt qq (by simpa only [hqt, hqq] using htq)
      (by simpa only [hqt, hqq] using htqne)
    have h12 : qq < qp := hlt qq qp (by simpa only [hqq, hqp'] using hqp) (by
      rw [hqq, hqp']
      exact fun h => hpq (Subtype.ext h.symm))
    let chain : LTSeries (PrimeSpectrum (C.X.presheaf.stalk p.1)) :=
      ⟨2, ![qt, qq, qp], by
        intro n
        fin_cases n
        · simpa using h01
        · simpa using h12⟩
    have hlength := Order.LTSeries.length_le_krullDim chain
    change (2 : WithBot ℕ∞) ≤ ringKrullDim (C.X.presheaf.stalk p.1) at hlength
    rw [p.2] at hlength
    norm_num at hlength
  obtain ⟨t, htp, htpne⟩ := hgen p
  have hno : ∀ x y : actualRRPrimeMeeting C p q, x ⤳ y → x = y := by
    intro x y hxy
    apply i.isEmbedding.injective
    by_contra hne
    have hpx : p.1 ⤳ i x := by
      apply specializes_iff_mem_closure.mpr
      rw [← actualRRPrimeImmersion_range C p]
      exact ⟨pullback.fst (actualRRPrimeImmersion C p)
        (actualRRPrimeImmersion C q) x, rfl⟩
    have hqx : q.1 ⤳ i x := by
      apply specializes_iff_mem_closure.mpr
      rw [← actualRRPrimeImmersion_range C q]
      refine ⟨pullback.snd (actualRRPrimeImmersion C p)
        (actualRRPrimeImmersion C q) x, ?_⟩
      exact congrArg (fun f : actualRRPrimeMeeting C p q ⟶ C.X => f x)
        (pullback.condition (f := actualRRPrimeImmersion C p)
          (g := actualRRPrimeImmersion C q)).symm
    have hpxne : p.1 ≠ i x := by
      intro heq
      exact hincomparable (by simpa only [← heq] using hqx)
    have hixy : i x ⤳ i y := hxy.map i.continuous
    let j := C.X.fromSpecStalk (i y)
    obtain ⟨qt, hqt⟩ : ∃ a : PrimeSpectrum (C.X.presheaf.stalk (i y)), j a = t := by
      change t ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact htp.trans (hpx.trans hixy)
    obtain ⟨qp, hqp⟩ : ∃ a : PrimeSpectrum (C.X.presheaf.stalk (i y)), j a = p.1 := by
      change p.1 ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact hpx.trans hixy
    obtain ⟨qx, hqx⟩ : ∃ a : PrimeSpectrum (C.X.presheaf.stalk (i y)), j a = i x := by
      change i x ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact hixy
    let qy := IsLocalRing.closedPoint (C.X.presheaf.stalk (i y))
    have hqy : j qy = i y := Scheme.fromSpecStalk_closedPoint
    have hlt : ∀ a b : PrimeSpectrum (C.X.presheaf.stalk (i y)),
        j a ⤳ j b → j a ≠ j b → a < b := by
      intro a b hab hne
      apply lt_of_le_of_ne
      · exact (PrimeSpectrum.le_iff_specializes _ _).mpr
          (j.isEmbedding.isInducing.specializes_iff.mp hab)
      · exact fun heq => hne (congrArg j heq)
    have h01 : qt < qp := hlt qt qp (by simpa only [hqt, hqp] using htp)
      (by simpa only [hqt, hqp] using htpne)
    have h12 : qp < qx := hlt qp qx (by simpa only [hqp, hqx] using hpx)
      (by simpa only [hqp, hqx] using hpxne)
    have h23 : qx < qy := hlt qx qy (by simpa only [hqx, hqy] using hixy)
      (by simpa only [hqx, hqy] using hne)
    let chain : LTSeries (PrimeSpectrum (C.X.presheaf.stalk (i y))) :=
      ⟨3, ![qt, qp, qx, qy], by
        intro n
        fin_cases n
        · simpa using h01
        · simpa using h12
        · simpa using h23⟩
    have hlength := Order.LTSeries.length_le_krullDim chain
    change (3 : WithBot ℕ∞) ≤ ringKrullDim (C.X.presheaf.stalk (i y)) at hlength
    have hbad := hlength.trans (hdim (i y))
    norm_num at hbad
  letI : PartialOrder (actualRRPrimeMeeting C p q) := specializationOrder _
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds
    (actualRRPrimeMeeting C p q)) ≤ 0
  rw [Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := actualRRPrimeMeeting C p q))]
  apply Order.krullDim_nonpos_iff_forall_isMax.mpr
  intro x y hxy
  exact le_of_eq (hno y x hxy)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRDistinctPrimeMeeting_finite"
  err.flush


/-- Apply the original projective closed zero-dimensional support proof
literally to this meeting. No arbitrary finite index type is introduced. -/
private theorem actualRRDistinctPrimeMeeting_finite
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : actualRRPrime C) (hpq : p ≠ q) :
    Finite (actualRRPrimeMeeting C p q) := by
  let i := actualRRPrimeMeetingImmersion C p q
  letI : IsClosedImmersion i := actualRRPrimeMeeting_isClosedImmersion C p q
  letI : IsProper C.f := C.proper
  letI : CompactSpace C.X := (quasiCompact_iff_compactSpace C.f).mp inferInstance
  letI : IsLocallyNoetherian C.X := LocallyOfFiniteType.isLocallyNoetherian C.f
  letI : IsLocallyNoetherian (actualRRPrimeMeeting C p q) :=
    LocallyOfFiniteType.isLocallyNoetherian i
  letI : IsLocallyArtinian (actualRRPrimeMeeting C p q) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero
      (actualRRDistinctPrimeMeeting_zeroDim C hdim p q hpq)
  letI : CompactSpace (actualRRPrimeMeeting C p q) := i.isClosedEmbedding.compactSpace
  letI : IsArtinianScheme (actualRRPrimeMeeting C p q) := {}
  infer_instance

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRDistinctPrimeMeeting_support"
  err.flush


/-- Exact original finite support, equally for horizontal/vertical pairs. -/
private def actualRRDistinctPrimeMeeting_support
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : actualRRPrime C) (hpq : p ≠ q) : Finset C.X := by
  letI := actualRRDistinctPrimeMeeting_finite C hdim p q hpq
  exact (Set.finite_range (actualRRPrimeMeetingImmersion C p q)).toFinset

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRDistinctPrimeMeeting_support_coe"
  err.flush


private theorem actualRRDistinctPrimeMeeting_support_coe
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : actualRRPrime C) (hpq : p ≠ q) :
    (actualRRDistinctPrimeMeeting_support C hdim p q hpq : Set C.X) =
      Set.range (actualRRPrimeMeetingImmersion C p q) := by
  exact Set.Finite.coe_toFinset _

#print axioms actualRRDistinctPrimeMeeting_zeroDim
#print axioms actualRRDistinctPrimeMeeting_finite
#print axioms actualRRDistinctPrimeMeeting_support_coe

/- PRIVATE extension after the actual distinct-prime meeting
boundary. Uses only the existing actual native/canonical closure definitions.
No native-image compatibility donor, extra affine premise, or new geometry
framework is imported. Preserve the frozen first meeting source unchanged. -/

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalClosureIso"
  err.flush


private def actualRRNativeVerticalClosureIso
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    originalVerticalComponentScheme C p (actualRRVerticalPlace C p hp)
      (actualRRVerticalPlace_image C p hp) ≅ actualRRPrimeClosure C p := by
  let i := actualRRPrimeImmersion C p
  let j := originalVerticalComponentImmersion C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  letI : IsClosedImmersion j := originalVerticalComponent_isClosedImmersion C p
    (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)
  have h : i.ker = j.ker :=
    (actualRRPrimeImmersion_kernel C p).trans
      (actualRRPrimeClosureIdeal_eq_verticalKernel C p hp)
  letI := IsClosedImmersion.isIso_lift i j h
  exact asIso (IsClosedImmersion.lift i j h.le)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalClosureIso_overX"
  err.flush


private theorem actualRRNativeVerticalClosureIso_overX
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    (actualRRNativeVerticalClosureIso C p hp).hom ≫ actualRRPrimeImmersion C p =
      originalVerticalComponentImmersion C p (actualRRVerticalPlace C p hp)
        (actualRRVerticalPlace_image C p hp) := by
  let i := actualRRPrimeImmersion C p
  let j := originalVerticalComponentImmersion C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)
  letI : IsClosedImmersion i := actualRRPrimeImmersion_isClosedImmersion C p
  letI : IsClosedImmersion j := originalVerticalComponent_isClosedImmersion C p
    (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)
  exact IsClosedImmersion.lift_fac _ _ _

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalPrimeCycle"
  err.flush


private abbrev actualRRNativeVerticalPrimeCycle
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : actualRRPrime C) : Scheme :=
  pullback
    (originalVerticalComponentImmersion C p (actualRRVerticalPlace C p hp)
      (actualRRVerticalPlace_image C p hp)) (actualRRPrimeImmersion C q)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalPrimeCycleInclusion"
  err.flush


private def actualRRNativeVerticalPrimeCycleInclusion
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : actualRRPrime C) :
    actualRRNativeVerticalPrimeCycle C p hp q ⟶
      originalVerticalComponentScheme C p (actualRRVerticalPlace C p hp)
        (actualRRVerticalPlace_image C p hp) :=
  pullback.fst _ _

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalPrimeCycle_isClosedImmersion"
  err.flush


private theorem actualRRNativeVerticalPrimeCycle_isClosedImmersion
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : actualRRPrime C) :
    IsClosedImmersion (actualRRNativeVerticalPrimeCycleInclusion C p hp q) := by
  letI := actualRRPrimeImmersion_isClosedImmersion C q
  change IsClosedImmersion (pullback.fst _ _)
  infer_instance

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalPrimeCycleIso"
  err.flush


/-- The actual native cycle is the same original scheme-theoretic meeting. -/
private def actualRRNativeVerticalPrimeCycleIso
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥) (q : actualRRPrime C) :
    actualRRNativeVerticalPrimeCycle C p hp q ≅ actualRRPrimeMeeting C p q := by
  let j := originalVerticalComponentImmersion C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)
  let e := actualRRNativeVerticalClosureIso C p hp
  exact asIso (pullback.map j (actualRRPrimeImmersion C q)
    (actualRRPrimeImmersion C p) (actualRRPrimeImmersion C q)
    e.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using
      (actualRRNativeVerticalClosureIso_overX C p hp).symm)
    (by simp))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRActualNativeCycleAffine.actualRRNativeVerticalPrimeCycle_isAffine"
  err.flush


/-- The affine-cycle input is derived for this exact distinct-prime cycle,
using proper plus quasi-finite, NOT assumed from finite support alone. -/
private theorem actualRRNativeVerticalPrimeCycle_isAffine
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : actualRRPrime C) (hpq : p ≠ q) :
    IsAffine (actualRRNativeVerticalPrimeCycle C p hp q) := by
  let Z := actualRRNativeVerticalPrimeCycle C p hp q
  let a := actualRRNativeVerticalPrimeCycleInclusion C p hp q
  let f := originalVerticalComponentToResidueField C p
    (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)
  let g := a ≫ f
  letI : IsClosedImmersion a := actualRRNativeVerticalPrimeCycle_isClosedImmersion C p hp q
  letI : IsProper f := originalVerticalComponentToResidueField_isProper C p
    (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)
  letI : IsProper g := inferInstance
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  have hzero : topologicalKrullDim Z ≤ 0 :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (actualRRNativeVerticalPrimeCycleIso C p hp q).hom.homeomorph.isHomeomorph).trans_le
        (actualRRDistinctPrimeMeeting_zeroDim C hdim p q hpq)
  letI : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero hzero
  letI : LocallyQuasiFinite g :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr (by
      intro b
      rw [isDiscrete_iff_discreteTopology]
      infer_instance)
  letI : IsFinite g := IsFinite.of_isProper_of_locallyQuasiFinite g
  exact isAffine_of_isAffineHom g

/- The only next donor field for the distinct-prime cycle remains its actual
locally-rank-one immersion ideal on V. It is not obtained merely by arbitrary
base change of the surface ideal. The original local equation must be proved
nonzero in the integral V stalk (distinct p,q), then the existing native
principal-ideal/local-frame producers apply. No such claim is admitted here. -/

#print axioms actualRRNativeVerticalClosureIso_overX
#print axioms actualRRNativeVerticalPrimeCycleIso
#print axioms actualRRNativeVerticalPrimeCycle_isAffine

end ArithCoh.Faltings.RiemannRochConstruction
