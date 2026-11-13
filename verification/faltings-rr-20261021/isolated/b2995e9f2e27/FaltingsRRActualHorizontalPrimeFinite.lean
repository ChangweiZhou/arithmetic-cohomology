import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! PRIVATE actual-horizontal-prime finite-over-base binding. SOURCE ONLY / UNCOMPILED.
This is an exact-carrier extraction from FaltingsRRActualPrimeGeometry.lean,
not a new geometric framework, supplied decomposition, or final RR claim.
It consumes only the accepted actual vertical geometry cut. No compiler has
been run for this file. The checked signed decomposition is unchanged. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev actualRRPrime :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

/-- The actual reduced closed prime closure, on the original surface. -/
private def actualRRPrimeClosureIdeal (p : actualRRPrime C) :
    C.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure ({p.1} : Set C.X))

private abbrev actualRRPrimeClosure (p : actualRRPrime C) : Scheme :=
  (actualRRPrimeClosureIdeal C p).subscheme

private def actualRRPrimeImmersion (p : actualRRPrime C) :
    actualRRPrimeClosure C p ⟶ C.X :=
  (actualRRPrimeClosureIdeal C p).subschemeι

private theorem actualRRPrimeImmersion_isClosedImmersion (p : actualRRPrime C) :
    IsClosedImmersion (actualRRPrimeImmersion C p) := by
  change IsClosedImmersion (actualRRPrimeClosureIdeal C p).subschemeι
  infer_instance

private theorem actualRRPrimeClosureToBase_isProper (p : actualRRPrime C) :
    IsProper (actualRRPrimeImmersion C p ≫ C.f) := by
  letI := actualRRPrimeImmersion_isClosedImmersion C p
  letI := C.proper
  infer_instance

private theorem actualRRPrimeImmersion_kernel (p : actualRRPrime C) :
    (actualRRPrimeImmersion C p).ker = actualRRPrimeClosureIdeal C p :=
  Scheme.IdealSheafData.ker_subschemeι _

private theorem actualRRPrimeImmersion_range (p : actualRRPrime C) :
    Set.range (actualRRPrimeImmersion C p) = closure ({p.1} : Set C.X) := by
  rw [actualRRPrimeImmersion, Scheme.IdealSheafData.range_subschemeι]
  rfl

/-- A vertical prime's finite base place is extracted from its actual image.
The caller does not supply a possibly unrelated place or image equation. -/
private def actualRRVerticalPlace (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨(C.f p.1).asIdeal, (C.f p.1).isPrime, hp⟩

private theorem actualRRVerticalPlace_image (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :
    C.f p.1 = originalFiniteBasePrime (actualRRVerticalPlace C p hp) := by
  apply PrimeSpectrum.ext
  rfl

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

end ArithCoh.Faltings.RiemannRochConstruction
