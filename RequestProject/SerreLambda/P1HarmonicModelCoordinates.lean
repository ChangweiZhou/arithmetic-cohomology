module

public import RequestProject.SerreLambda.P1HarmonicTraceNormalization
public import RequestProject.SerreLambda.P1SerreTargetComparison
public import RequestProject.SerreLambda.S3BSerreTwoTermComparison

/-! Fixed harmonic coordinates of the original P¹ finite models. Each map
uses the actual model augmentation, the actual sheaf comparison, the original
Laurent Čech isomorphism and harmonic projection. No cohomology isomorphism
or finite trace map is chosen to prescribe its normalization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.SerreLambda
section Harmonic
variable (R : Type) [CommRing R] (n : ℤ)

abbrev p1HarmonicDifferential : H0sub R 1 n →ₗ[R] HNsub R 1 n := 0

instance p1HarmonicH0_free : Module.Free R (H0sub R 1 n) :=
  Module.Free.of_basis (h0Basis R 1 n)

instance p1HarmonicH1_free : Module.Free R (HNsub R 1 n) :=
  Module.Free.of_basis (hNBasis R 1 n)

instance p1HarmonicH0_finite : Module.Finite R (H0sub R 1 n) :=
  Module.Finite.of_basis (h0Basis R 1 n)

instance p1HarmonicH1_finite : Module.Finite R (HNsub R 1 n) :=
  Module.Finite.of_basis (hNBasis R 1 n)

/-- The identity model of the actual zero-differential harmonic modules. -/
def p1HarmonicIdentityModel : FiniteProjectiveModel R (p1HarmonicDifferential R n) where
  P0 := H0sub R 1 n
  P1 := HNsub R 1 n
  d := 0
  toC := TwoTermHom.id 0
  quasiIso := isQuasiIso_id 0

/-- The original harmonic terms in literal two-term integer coordinates. -/
def p1HarmonicTwoTermComplex : CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain (p1HarmonicDifferential R n)).extend ComplexShape.embeddingUpNat

theorem p1HarmonicComplex_isZero (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    IsZero ((harmonicCx R 1 n).complex.X k) := by
  have ht : harmonicTerm R 1 n k = ⊥ := by simp [harmonicTerm, hk0, hk1]
  letI : Subsingleton ((harmonicCx R 1 n).complex.X k) := by
    change Subsingleton ↥(harmonicTerm R 1 n k)
    rw [ht]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton _

theorem p1HarmonicTwoTerm_isZero (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    IsZero ((p1HarmonicTwoTermComplex R n).X k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    apply ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
      ComplexShape.embeddingUpNat (i := q) rfl).isZero_iff.mpr
    rcases q with _ | _ | q
    · exact False.elim (hk0 rfl)
    · exact False.elim (hk1 rfl)
    · exact isZero_zero (ModuleCat R)
  · exact (twoTermCochain (p1HarmonicDifferential R n)).isZero_extend_X
      ComplexShape.embeddingUpNat k (fun q => by change (q : ℤ) ≠ k; omega)

/-- This isomorphism reads degree zero and one by the accepted literal
harmonic coordinates; it supplies no arbitrary finite-basis choices. -/
def p1HarmonicTwoTermIso :
    (harmonicCx R 1 n).complex ≅ p1HarmonicTwoTermComplex R n := by
  apply twoTermComplexIsoOfCoordinates _ _ 1
    ((p1HarmonicZeroCoordinates R n).toModuleIso ≪≫
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 0) rfl).symm)
    ((p1HarmonicOneCoordinates R n).toModuleIso ≪≫
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 1) rfl).symm)
    (p1HarmonicComplex_isZero R n) (p1HarmonicTwoTerm_isZero R n)
  have hh : (harmonicCx R 1 n).complex.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (constSys (Fin 2) R).d x.val = 0
    exact LinearMap.mem_ker.mp (harmonicTerm_le_ker n 0 x.property)
  have ht : (p1HarmonicTwoTermComplex R n).d 0 1 = 0 := by
    rw [show (p1HarmonicTwoTermComplex R n).d 0 1 =
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 0) rfl).hom ≫
      (twoTermCochain (p1HarmonicDifferential R n)).d 0 1 ≫
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 1) rfl).inv from
      HomologicalComplex.extend_d_eq _ _ rfl rfl]
    simp [twoTermCochain_d_zero, p1HarmonicDifferential] <;> rfl
  change _ ≫ (p1HarmonicTwoTermComplex R n).d 0 1 =
    (harmonicCx R 1 n).complex.d 0 1 ≫ _
  rw [hh, ht, comp_zero, zero_comp]

/-- Literal readback of the degree-zero coordinate isomorphism. -/
theorem p1HarmonicTwoTermIso_hom_zero :
    (p1HarmonicTwoTermIso R n).hom.f 0 ≫
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 0) rfl).hom =
      (p1HarmonicZeroCoordinates R n).toModuleIso.hom := by
  change ((p1HarmonicZeroCoordinates R n).toModuleIso.hom ≫ _) ≫ _ = _
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Literal readback of the degree-one coordinate isomorphism. -/
theorem p1HarmonicTwoTermIso_hom_one :
    (p1HarmonicTwoTermIso R n).hom.f 1 ≫
      ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
        ComplexShape.embeddingUpNat (i := 1) rfl).hom =
      (p1HarmonicOneCoordinates R n).toModuleIso.hom := by
  change ((p1HarmonicOneCoordinates R n).toModuleIso.hom ≫ _) ≫ _ = _
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse coordinates preserve the original degree-zero cochain. -/
theorem p1HarmonicTwoTermIso_inv_zero :
    ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
      ComplexShape.embeddingUpNat (i := 0) rfl).inv ≫
      (p1HarmonicTwoTermIso R n).inv.f 0 =
      (p1HarmonicZeroCoordinates R n).toModuleIso.inv := by
  change _ ≫ (_ ≫ (p1HarmonicZeroCoordinates R n).toModuleIso.inv) = _
  simp only [Iso.symm_inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The inverse coordinates preserve the original degree-one cochain. -/
theorem p1HarmonicTwoTermIso_inv_one :
    ((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
      ComplexShape.embeddingUpNat (i := 1) rfl).inv ≫
      (p1HarmonicTwoTermIso R n).inv.f 1 =
      (p1HarmonicOneCoordinates R n).toModuleIso.inv := by
  change _ ≫ (_ ≫ (p1HarmonicOneCoordinates R n).toModuleIso.inv) = _
  simp only [Iso.symm_inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The actual degree-zero harmonic trace component in those exact finite
coordinates is the accepted positive residue functional. -/
theorem p1HarmonicTrace_component_zero
    (y : H0sub R 1 (-n - 2)) (x : HNsub R 1 n) :
    ((harmonicTraceMap R 1 n (-n - 2)).f 0).hom
      (((p1HarmonicTwoTermIso R (-n - 2)).inv.f 0).hom
        (((twoTermCochain (p1HarmonicDifferential R (-n - 2))).extendXIso
          ComplexShape.embeddingUpNat (i := 0) rfl).inv.hom y))
      (((p1HarmonicTwoTermIso R n).inv.f 1).hom
        (((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
          ComplexShape.embeddingUpNat (i := 1) rfl).inv.hom x)) =
      p1HarmonicTrace0 R n y x := by
  have hy := congrArg (fun f => f.hom y) (p1HarmonicTwoTermIso_inv_zero R (-n - 2))
  have hx := congrArg (fun f => f.hom x) (p1HarmonicTwoTermIso_inv_one R n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy hx
  refine (congrArg₂ (fun yy xx => ((harmonicTraceMap R 1 n (-n - 2)).f 0).hom yy xx)
    hy hx).trans ?_
  simpa only [LinearEquiv.apply_symm_apply] using
    (p1HarmonicTrace0_original R n
      ((p1HarmonicZeroCoordinates R (-n - 2)).symm y)
      ((p1HarmonicOneCoordinates R n).symm x))

/-- Degree one has the same coefficient-one residue convention. -/
theorem p1HarmonicTrace_component_one
    (y : HNsub R 1 (-n - 2)) (x : H0sub R 1 n) :
    ((harmonicTraceMap R 1 n (-n - 2)).f 1).hom
      (((p1HarmonicTwoTermIso R (-n - 2)).inv.f 1).hom
        (((twoTermCochain (p1HarmonicDifferential R (-n - 2))).extendXIso
          ComplexShape.embeddingUpNat (i := 1) rfl).inv.hom y))
      (((p1HarmonicTwoTermIso R n).inv.f 0).hom
        (((twoTermCochain (p1HarmonicDifferential R n)).extendXIso
          ComplexShape.embeddingUpNat (i := 0) rfl).inv.hom x)) =
      p1HarmonicTrace1 R n y x := by
  have hy := congrArg (fun f => f.hom y) (p1HarmonicTwoTermIso_inv_one R (-n - 2))
  have hx := congrArg (fun f => f.hom x) (p1HarmonicTwoTermIso_inv_zero R n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy hx
  refine (congrArg₂ (fun yy xx => ((harmonicTraceMap R 1 n (-n - 2)).f 1).hom yy xx)
    hy hx).trans ?_
  simpa only [LinearEquiv.apply_symm_apply] using
    (p1HarmonicTrace1_original R n
      ((p1HarmonicOneCoordinates R (-n - 2)).symm y)
      ((p1HarmonicZeroCoordinates R n).symm x))

/-- The original Laurent trace retracts through its original harmonic
inclusions and projections, retaining both actual residue components. -/
theorem p1LaurentTrace_harmonic_homotopy :
    Nonempty (Homotopy (laurentTraceMap R 1 n (-n - 2))
      (harmonicProj R 1 (-n - 2) ≫ harmonicTraceMap R 1 n (-n - 2) ≫
        dualCxMap (N := (1 : ℤ)) (harmonicProj R 1 n))) := by
  let t := laurentTraceMap R 1 n (-n - 2)
  have HB := ((laurentRetraction R 1 (by decide) (-n - 2)).homotopyHomInvId).compRight
    (t ≫ dualCxMap (N := (1 : ℤ)) (harmonicIncl R 1 n) ≫
      dualCxMap (N := (1 : ℤ)) (harmonicProj R 1 n))
  have HA := (dualCxHomotopy (N := (1 : ℤ))
    (laurentRetraction R 1 (by decide) n).homotopyHomInvId).compLeft t
  have H1 : Homotopy
      (harmonicProj R 1 (-n - 2) ≫ harmonicTraceMap R 1 n (-n - 2) ≫
        dualCxMap (N := (1 : ℤ)) (harmonicProj R 1 n))
      (t ≫ dualCxMap (N := (1 : ℤ)) (harmonicIncl R 1 n) ≫
        dualCxMap (N := (1 : ℤ)) (harmonicProj R 1 n)) := by
    simpa only [laurentRetraction, harmonicTraceMap, Category.assoc, Category.id_comp] using HB
  have H2 : Homotopy
      (t ≫ dualCxMap (N := (1 : ℤ)) (harmonicIncl R 1 n) ≫
        dualCxMap (N := (1 : ℤ)) (harmonicProj R 1 n)) t := by
    simpa only [laurentRetraction, dualCxMap_comp, dualCxMap_id,
      Category.assoc, Category.comp_id] using HA
  exact ⟨(H1.trans H2).symm⟩

end Harmonic

section Model
variable (K : Type) [Field K] [NumberField K]
  (L : (p1SerreLCICurve K).X.Modules) (hL : LocallyRankOne L) (n : ℤ)
  (e : (Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj L ≅
    PNTwist (𝓞 K) 1 n)
  (M : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L))

/-- The actual original augmented model, followed by the fixed geometric,
Laurent and harmonic coordinates. -/
def p1ModelToHarmonicComplex :
    finiteProjectiveModelComplex M ⟶ p1HarmonicTwoTermComplex (𝓞 K) n :=
  commonCechModelToFullZ (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L M ≫
    (serreSheafCechFunctorZ (𝓞 K) 1).map e.hom ≫
    (twistLaurentCechIso (𝓞 K) 1 n).inv ≫ harmonicProj (𝓞 K) 1 n ≫
    (p1HarmonicTwoTermIso (𝓞 K) n).hom

include hL in
/-- Only ordinary geometric and Laurent quasi-isomorphisms are used. -/
theorem p1ModelToHarmonicComplex_quasiIso : QuasiIso (p1ModelToHarmonicComplex K L n e M) := by
  letI := commonCechModelToFullZ_quasiIso (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L hL M
  letI : QuasiIso (harmonicProj (𝓞 K) 1 n) :=
    (laurentRetraction (𝓞 K) 1 (by decide) n).quasiIso_hom
  exact inferInstanceAs (QuasiIso (_ ≫ _ ≫ _ ≫ _ ≫ _))

/-- The same actual coordinates as a literal finite two-component map. -/
def p1ModelHarmonicCoordinates : TwoTermHom M.d (p1HarmonicDifferential (𝓞 K) n) :=
  twoTermHomOfCochainMap
    ((ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor (ModuleCat (𝓞 K))).preimage
      (p1ModelToHarmonicComplex K L n e M))

/-- The literal degree-zero finite coordinate is the original harmonic
projection read through the original extension coordinate. -/
theorem p1ModelHarmonicCoordinates_zero (x : M.P0) :
    (p1ModelHarmonicCoordinates K L n e M).f0 x =
      p1HarmonicZeroCoordinates (𝓞 K) n
        (((harmonicProj (𝓞 K) 1 n).f 0).hom
          (((commonCechModelToFullZ (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L M ≫
            (serreSheafCechFunctorZ (𝓞 K) 1).map e.hom ≫
            (twistLaurentCechIso (𝓞 K) 1 n).inv).f 0).hom
            (((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv.hom x))) := by
  have h := p1HarmonicTwoTermIso_hom_zero (𝓞 K) n
  exact congrArg (fun f => f.hom
    (((harmonicProj (𝓞 K) 1 n).f 0).hom
      (((commonCechModelToFullZ (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L M ≫
        (serreSheafCechFunctorZ (𝓞 K) 1).map e.hom ≫
        (twistLaurentCechIso (𝓞 K) 1 n).inv).f 0).hom
        (((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv.hom x)))) h

/-- Degree one retains the full original cokernel coordinate, read by the
same concrete harmonic projection. -/
theorem p1ModelHarmonicCoordinates_one (x : M.P1) :
    (p1ModelHarmonicCoordinates K L n e M).f1 x =
      p1HarmonicOneCoordinates (𝓞 K) n
        (((harmonicProj (𝓞 K) 1 n).f 1).hom
          (((commonCechModelToFullZ (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L M ≫
            (serreSheafCechFunctorZ (𝓞 K) 1).map e.hom ≫
            (twistLaurentCechIso (𝓞 K) 1 n).inv).f 1).hom
            (((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).inv.hom x))) := by
  have h := p1HarmonicTwoTermIso_hom_one (𝓞 K) n
  exact congrArg (fun f => f.hom
    (((harmonicProj (𝓞 K) 1 n).f 1).hom
      (((commonCechModelToFullZ (p1SerreLCICurve K).toProjectiveFlatRelativeCurve L M ≫
        (serreSheafCechFunctorZ (𝓞 K) 1).map e.hom ≫
        (twistLaurentCechIso (𝓞 K) 1 n).inv).f 1).hom
        (((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).inv.hom x)))) h

include hL in
/-- These actual coordinates preserve the original kernel and full cokernel. -/
theorem p1ModelHarmonicCoordinates_isQuasiIso :
    IsQuasiIso (p1ModelHarmonicCoordinates K L n e M) := by
  apply twoTermHomOfCochainMap_isQuasiIso
  apply (HomologicalComplex.quasiIso_extendMap_iff _ _ _ ComplexShape.embeddingUpNat).mp
  rw [show HomologicalComplex.extendMap
      ((ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor (ModuleCat (𝓞 K))).preimage
        (p1ModelToHarmonicComplex K L n e M)) ComplexShape.embeddingUpNat =
      p1ModelToHarmonicComplex K L n e M from
    (ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor (ModuleCat (𝓞 K))).map_preimage _]
  exact p1ModelToHarmonicComplex_quasiIso K L hL n e M

end Model

section ArithmeticEndpoints
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The source coordinates use only the original identity-pushforward iso. -/
def p1SourceHarmonicCoordinates
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve (PNTwist (𝓞 K) 1 n))) :=
  p1ModelHarmonicCoordinates K (PNTwist (𝓞 K) 1 n) n
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app (PNTwist (𝓞 K) 1 n)) M

/-- The target coordinates use the independently multiplication-normalized
complementary-twist comparison, never the Serre trace itself. -/
def p1TargetHarmonicCoordinates
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))) :=
  p1ModelHarmonicCoordinates K _ (-n - 2)
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app _ ≪≫ p1SerreTargetTwistIso K n hL) N

end ArithmeticEndpoints
end ArithCoh.SerreLambda
