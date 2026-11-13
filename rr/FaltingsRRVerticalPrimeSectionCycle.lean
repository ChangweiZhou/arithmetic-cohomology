import FaltingsRRActualPositiveSectionZeroIdeal
import FaltingsRRVerticalNativeSectionDegree
import FaltingsRRVerticalNativeDegreeWord
import FaltingsRRVerticalPrimeCycleFinite
import RequestProject.ClosedImmersion.PushforwardSectionsCore

/-! The actual restricted positive singleton
section is nonzero for distinct original primes. Its native zero scheme is
the original native p-by-q cycle, over the native component, and its
independently defined native degree is that cycle's coordinate dimension.
The local-length/cardinality readback is deliberately not repeated here. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Faltings.Calculus ArithCoh.TwistGeneration
open scoped Classical
local macro "primeSectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "primeSectionCycle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeCycleAffine
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "primeSectionDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRDistinctPrime_not_specializes"
  err.flush


/-- Exact extraction of the nested hgen/ hincomparable proof in
FaltingsRRActualNativeCycleAffine.actualRRDistinctPrimeMeeting_zeroDim.
The original local-stalk chain is unchanged; no new dimension hypothesis. -/
theorem actualRRDistinctPrime_not_specializes
    (p q : (primeSectionLines% actualRRPrime) C) (hpq : p ≠ q) : ¬ q.1 ⤳ p.1 := by
  have hgen : ∀ r : (primeSectionLines% actualRRPrime) C,
      ∃ t : C.X, t ⤳ r.1 ∧ t ≠ r.1 := by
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

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (primeSectionLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (q : (primeSectionLines% actualRRPrime) C)
local notation "v" => (primeSectionDegree% actualRRVerticalPlace) C p hp
local notation "hx" => (primeSectionDegree% actualRRVerticalPlace_image) C p hp
local notation "V" => originalVerticalComponentScheme C p v hx
local notation "jV" => originalVerticalComponentImmersion C p v hx
local notation "πV" => originalVerticalComponentToResidueField C p v hx
local notation "iq" => (primeSectionLines% actualRRPrimeImmersion) C q
local notation "Wq" => (primeSectionLines% actualRRDivisorSheaf) C hregular hdim
  (finitePrime ((primeSectionLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "hWq" => (primeSectionLines% actualRRDivisorSheaf_locallyRankOne)
  C hregular hdim (finitePrime ((primeSectionLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "L" => CategoryTheory.Functor.obj (Scheme.Modules.pullback jV) Wq
local notation "hL" => pullback_locallyRankOne jV Wq hWq
local notation "s" => actualRRPrimeSingletonPullbackSection C hregular hdim q jV
local notation "Zpq" => (primeSectionCycle% actualRRNativeVerticalPrimeCycle) C p hp q
local notation "apq" => (primeSectionCycle% actualRRNativeVerticalPrimeCycleInclusion) C p hp q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.primeSection_nativeClosed"
  err.flush


local instance primeSection_nativeClosed : IsClosedImmersion jV :=
  originalVerticalComponent_isClosedImmersion C p v hx

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.primeSection_originalClosed"
  err.flush

local instance primeSection_originalClosed : IsClosedImmersion iq :=
  (primeSectionLines% actualRRPrimeImmersion_isClosedImmersion) C q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.primeSection_nativeSeparated"
  err.flush

local instance primeSection_nativeSeparated : Scheme.IsSeparated (V) :=
  originalVerticalComponent_isSeparated C p v hx

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.primeSection_cycleClosed"
  err.flush

local instance primeSection_cycleClosed : IsClosedImmersion apq :=
  (primeSectionCycle% actualRRNativeVerticalPrimeCycle_isClosedImmersion) C p hp q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeCanonicalSection_ne_zero"
  err.flush


/-- A zero section would make the pulled-back original q ideal have full
support, placing the original p point in closure(q), contrary to the existing
height-one incomparability argument. No regular/nonzero section is supplied. -/
theorem actualRRNativePrimeCanonicalSection_ne_zero (hpq : p ≠ q) : s ≠ 0 := by
  intro hs
  letI : CompactSpace V := originalVerticalComponent_compactSpace C p v hx
  obtain ⟨𝔘, ⟨A⟩⟩ := ArithCoh.ClosedImmersion.exists_finiteAffineAtlas L
    (localFrames_of_locallyRankOne L hL)
  have hz := actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q jV 𝔘 A
  have hbot : (finiteFrameSectionZeroImmersion L 𝔘 A s).ker = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun k => ⟨𝔘.U k, 𝔘.isAffine k⟩) 𝔘.covers
    intro k
    rw [finiteFrameSectionZeroImmersion_ideal]
    simp only [lineSectionCoordinateIdeal, hs, map_zero,
      Ideal.span_singleton_zero, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  have hc : (Scheme.Hom.ker (iq)).comap jV = ⊥ := hz.symm.trans hbot
  obtain ⟨x, hxpoint⟩ : ∃ x : V, jV x = p.1 := by
    change p.1 ∈ Set.range jV
    rw [originalVerticalComponentImmersion_range C p v hx]
    exact subset_closure (Set.mem_singleton p.1)
  have hsupp : x ∈ ((Scheme.Hom.ker (iq)).comap jV).support := by
    rw [hc, Scheme.IdealSheafData.support_bot]
    trivial
  rw [Scheme.IdealSheafData.support_comap] at hsupp
  change jV x ∈ (Scheme.Hom.ker (iq)).support at hsupp
  have hsupport := congrArg (fun T : Set C.X => jV x ∈ T)
    (Scheme.Hom.support_ker (iq))
  have hclosure := hsupport.mp hsupp
  rw [(primeSectionLines% actualRRPrimeImmersion_range) C q,
    closure_closure, hxpoint] at hclosure
  exact actualRRDistinctPrime_not_specializes C p q hpq
    (specializes_iff_mem_closure.mpr hclosure)

variable (𝔘 : FiniteAffineCover (originalVerticalComponentScheme C p ((primeSectionDegree% actualRRVerticalPlace) C p hp) ((primeSectionDegree% actualRRVerticalPlace_image) C p hp)))
  (A : LineBundleAtlas ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p ((primeSectionDegree% actualRRVerticalPlace) C p hp) ((primeSectionDegree% actualRRVerticalPlace_image) C p hp))).obj
    ((primeSectionLines% actualRRDivisorSheaf) C hregular hdim
      (finitePrime ((primeSectionLines% actualRRPrime) C) (InfinitePlace K) q))) 𝔘)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeSectionZeroCycleIso"
  err.flush


/-- Original zero scheme ≅ original native cycle, by equality of the actual
closed-immersion kernels. This iso remains over V; it is not a point bijection. -/
def actualRRNativePrimeSectionZeroCycleIso :
    finiteFrameSectionZeroScheme L 𝔘 A s ≅ Zpq := by
  let a := finiteFrameSectionZeroImmersion L 𝔘 A s
  letI : IsClosedImmersion a := finiteFrameSectionZeroImmersion_isClosed L 𝔘 A s
  have h : (Scheme.Hom.ker (apq)) = a.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion iq jV).trans
      (actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q jV 𝔘 A).symm
  letI := IsClosedImmersion.isIso_lift apq a h
  exact asIso (IsClosedImmersion.lift apq a h.le)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeSectionZeroCycleIso_overComponent"
  err.flush


theorem actualRRNativePrimeSectionZeroCycleIso_overComponent :
    (actualRRNativePrimeSectionZeroCycleIso C hregular hdim p hp q 𝔘 A).hom ≫ apq =
      finiteFrameSectionZeroImmersion L 𝔘 A s := by
  exact IsClosedImmersion.lift_fac _ _ _

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeSectionZero_coordinateEquiv"
  err.flush


/-- The SAME scheme iso induces an isomorphism of actual κ(v)-coordinate
algebras. Scalar compatibility follows from its over-component square and
baseHom_comp, not from an independently chosen field/vector-space iso. -/
def actualRRNativePrimeSectionZero_coordinateEquiv :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
    let Z := finiteFrameSectionZeroScheme L 𝔘 A s
    let a := finiteFrameSectionZeroImmersion L 𝔘 A s
    letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ πV)).toAlgebra
    letI : Algebra k Γ(Zpq, ⊤) := (baseHom (apq ≫ πV)).toAlgebra
    Γ(Z, ⊤) ≃ₐ[k] Γ(Zpq, ⊤) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  let Z := finiteFrameSectionZeroScheme L 𝔘 A s
  let a := finiteFrameSectionZeroImmersion L 𝔘 A s
  letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ πV)).toAlgebra
  letI : Algebra k Γ(Zpq, ⊤) := (baseHom (apq ≫ πV)).toAlgebra
  let e := actualRRNativePrimeSectionZeroCycleIso C hregular hdim p hp q 𝔘 A
  let eR : Γ(Z, ⊤) ≃+* Γ(Zpq, ⊤) := (asIso e.inv.appTop).commRingCatIsoToRingEquiv
  have he : e.hom ≫ apq = a :=
    actualRRNativePrimeSectionZeroCycleIso_overComponent C hregular hdim p hp q 𝔘 A
  have hi : e.inv ≫ a = apq := (e.inv_comp_eq).mpr he.symm
  have hscalar : e.inv.appTop.hom.comp (baseHom (a ≫ πV)) =
      baseHom (apq ≫ πV) := by
    rw [← ArithCoh.ClosedImmersion.baseHom_comp, ← Category.assoc, hi]
  exact AlgEquiv.ofRingEquiv (f := eR) (fun r =>
    congrArg (fun t : k →+* Γ(Zpq, ⊤) => t r) hscalar)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeRestrictionDegree_cycle"
  err.flush


/-- The independent native prime restriction degree is the degree of its
literal original finite native cycle. Both singleton units have already been
accounted for by actualRRNativeFinitePrimeRestrictionDegree. -/
theorem actualRRNativePrimeRestrictionDegree_cycle (hpq : p ≠ q) :
    letI : IsAffine Zpq :=
      (primeSectionCycle% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
    actualRRNativePrimeRestrictionDegree C p hp hregular hdim q =
      (originalVerticalComponent_affineCycle_degree C p v hx Zpq apq : ℤ) := by
  let hs := actualRRNativePrimeCanonicalSection_ne_zero C hregular hdim p hp q hpq
  let hz := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx L hL s hs
  let U := Classical.choose hz
  let B := Classical.choose (Classical.choose_spec hz)
  let Z := finiteFrameSectionZeroScheme L U B s
  let a := finiteFrameSectionZeroImmersion L U B s
  letI : IsClosedImmersion a := finiteFrameSectionZeroImmersion_isClosed L U B s
  letI : IsFinite (a ≫ πV) := (Classical.choose_spec (Classical.choose_spec hz)).1
  letI : IsAffine Z := isAffine_of_isAffineHom (a ≫ πV)
  letI : IsFinite (apq ≫ πV) := actualRRNativeVerticalPrimeCycle_isFinite C hdim p hp q hpq
  letI : IsAffine Zpq := isAffine_of_isAffineHom (apq ≫ πV)
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ πV)).toAlgebra
  letI : Algebra k Γ(Zpq, ⊤) := (baseHom (apq ≫ πV)).toAlgebra
  have hcoord : originalVerticalComponent_affineCycle_degree C p v hx Z a =
      originalVerticalComponent_affineCycle_degree C p v hx Zpq apq :=
    (actualRRNativePrimeSectionZero_coordinateEquiv
      C hregular hdim p hp q U B).toLinearEquiv.finrank_eq
  have hdegree := actualRRNativeLineDegree_sectionZero C p hp L hL s hs
  change (primeSectionDegree% actualRRNativeLineDegree) C p hp L hL =
    (originalVerticalComponent_affineCycle_degree C p v hx Z a : ℤ) at hdegree
  have hword : actualRRNativePrimeRestrictionDegree C p hp hregular hdim q =
      (primeSectionDegree% actualRRNativeLineDegree) C p hp L hL :=
    (actualRRNativeFinitePrimeRestrictionDegree C p hp hregular hdim q).symm
  exact hword.trans (hdegree.trans (congrArg (fun n : ℕ => (n : ℤ)) hcoord))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeSectionCycle.actualRRNativePrimeRestrictionDegree_coordinate"
  err.flush


/-- Exact coordinate-ring endpoint for the retained finite-k local-length
application. The scalar action is baseHom(apq ≫ πV), with nilpotents retained. -/
theorem actualRRNativePrimeRestrictionDegree_coordinate (hpq : p ≠ q) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
    letI : Algebra k Γ(Zpq, ⊤) := (baseHom (apq ≫ πV)).toAlgebra
    actualRRNativePrimeRestrictionDegree C p hp hregular hdim q =
      (Module.finrank k Γ(Zpq, ⊤) : ℤ) := by
  letI : IsAffine Zpq :=
    (primeSectionCycle% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
  exact actualRRNativePrimeRestrictionDegree_cycle C hregular hdim p hp q hpq

end ArithCoh.Faltings.RiemannRochConstruction

/- Full-type and transitive axiom audits. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRDistinctPrime_not_specializes
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRDistinctPrime_not_specializes
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeCanonicalSection_ne_zero
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeCanonicalSection_ne_zero
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZeroCycleIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZeroCycleIso
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZeroCycleIso_overComponent
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZeroCycleIso_overComponent
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZero_coordinateEquiv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeSectionZero_coordinateEquiv
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeRestrictionDegree_cycle
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeRestrictionDegree_cycle
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeRestrictionDegree_coordinate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativePrimeRestrictionDegree_coordinate
