import FaltingsRROriginalCartierConePairing

/-! SOURCE ONLY / UNCOMPILED. Descent of the fixed original +/+ cone
calculation. Boundary cancellation uses only the accepted all-column
Laurent chain identity and STRICT polynomial-transpose naturality. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
open ArithCoh.PNSerre ArithCoh.SerreLambda
local macro "conePair%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section Descent
variable {R : Type} [CommRing R] {N : ℕ} {P Q : PolyData R N}
  (f : PolyDataHom Q P)
local notation "TP" => (totT R N P (allSlots P) (allSlots_ok P)).complex
local notation "TQ" => (totT R N Q (allSlots Q) (allSlots_ok Q)).complex
local notation "GP" => (totG R N P (allSlots P) (allSlots_ok P)).complex
local notation "GQ" => (totG R N Q (allSlots Q) (allSlots_ok Q)).complex
local notation "CP" => mappingCone f.primalTotalMap
local notation "CD" => mappingCone f.dualTotalMap
local notation "raw" => (conePair% cartierConeRawPairing) f
local notation "xf" => (conePair% cartierConeFirst) f
local notation "xs" => (conePair% cartierConeSecond) f
local notation "zf" => (conePair% cartierDualConeFirst) f
local notation "zs" => (conePair% cartierDualConeSecond) f

private theorem cartierPrimal_cycle_components (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    (TQ).d 1 2 (xf x) = 0 ∧ f.primalTotalMap.f 1 (xf x) + (TP).d 0 1 (xs x) = 0 := by
  have h1 := congrArg (fun g => g x) (mappingCone.d_fst_v f.primalTotalMap 0 1 2 rfl rfl)
  have h2 := congrArg (fun g => g x) (mappingCone.d_snd_v f.primalTotalMap 0 1 rfl)
  simp only [ModuleCat.comp_apply, ModuleCat.neg_apply, ModuleCat.add_apply,
    hx, map_zero, map_neg] at h1 h2
  exact ⟨neg_eq_zero.mp h1.symm, h2.symm⟩

private theorem cartierDual_cycle_components (z : (CD).X ((N : ℤ)-1))
    (hz : (CD).d ((N : ℤ)-1) N z = 0) :
    (GP).d N (N+1) (zf z) = 0 ∧
      f.dualTotalMap.f N (zf z) + (GQ).d ((N : ℤ)-1) N (zs z) = 0 := by
  have h1 := congrArg (fun g => g z)
    (mappingCone.d_fst_v f.dualTotalMap ((N : ℤ)-1) N (N+1) (by omega) rfl)
  have h2 := congrArg (fun g => g z)
    (mappingCone.d_snd_v f.dualTotalMap ((N : ℤ)-1) N (by omega))
  simp only [ModuleCat.comp_apply, ModuleCat.neg_apply, ModuleCat.add_apply,
    hz, map_zero, map_neg] at h1 h2
  exact ⟨neg_eq_zero.mp h1.symm, h2.symm⟩

/-- The three needed instances of the ORIGINAL total chain identity. -/
private theorem cartierTau_middle (P : PolyData R N)
    (u : (totG R N P (allSlots P) (allSlots_ok P)).X ((N : ℤ)-1))
    (b : (totT R N P (allSlots P) (allSlots_ok P)).X 0) :
    localTotPairing P N ((totG R N P (allSlots P) (allSlots_ok P)).D ((N : ℤ)-1) u.val) b.val =
      -localTotPairing P ((N : ℤ)-1) u.val
        ((totT R N P (allSlots P) (allSlots_ok P)).D 0 b.val) := by
  have hb : b.val ∈ (totT R N P (allSlots P) (allSlots_ok P)).X
      ((N : ℤ)-(((N : ℤ)-1)+1)) := by
    simpa only [show (N : ℤ)-(((N : ℤ)-1)+1)=0 by omega] using b.property
  have h := localTotPairing_chain P (allSlots_ok P) ((N : ℤ)-1)
    u.val b.val u.property hb
  simpa only [show (N : ℤ)-1+1=N by omega,
    show (N : ℤ)-(((N : ℤ)-1)+1)=0 by omega,
    show (N : ℤ)-((N : ℤ)-1)=1 by omega,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul] using h

private theorem cartierTau_lower (P : PolyData R N)
    (v : (totG R N P (allSlots P) (allSlots_ok P)).X ((N : ℤ)-2))
    (a : (totT R N P (allSlots P) (allSlots_ok P)).X 1) :
    localTotPairing P ((N : ℤ)-1)
      ((totG R N P (allSlots P) (allSlots_ok P)).D ((N : ℤ)-2) v.val) a.val =
    localTotPairing P ((N : ℤ)-2) v.val
      ((totT R N P (allSlots P) (allSlots_ok P)).D 1 a.val) := by
  have ha : a.val ∈ (totT R N P (allSlots P) (allSlots_ok P)).X
      ((N : ℤ)-(((N : ℤ)-2)+1)) := by
    simpa only [show (N : ℤ)-(((N : ℤ)-2)+1)=1 by omega] using a.property
  have h := localTotPairing_chain P (allSlots_ok P) ((N : ℤ)-2)
    v.val a.val v.property ha
  norm_num only [show (N : ℤ)-2+1=(N : ℤ)-1 by omega,
    show (N : ℤ)-(((N : ℤ)-2)+1)=1 by omega,
    show (N : ℤ)-((N : ℤ)-2)=2 by omega] at h
  simpa using h

private theorem cartierTau_upper (P : PolyData R N)
    (u : (totG R N P (allSlots P) (allSlots_ok P)).X N)
    (b : (totT R N P (allSlots P) (allSlots_ok P)).X (-1)) :
    localTotPairing P ((N : ℤ)+1)
      ((totG R N P (allSlots P) (allSlots_ok P)).D N u.val) b.val =
    localTotPairing P N u.val
      ((totT R N P (allSlots P) (allSlots_ok P)).D (-1) b.val) := by
  have hb : b.val ∈ (totT R N P (allSlots P) (allSlots_ok P)).X
      ((N : ℤ)-((N : ℤ)+1)) := by
    simpa only [show (N : ℤ)-((N : ℤ)+1)= -1 by omega] using b.property
  have h := localTotPairing_chain P (allSlots_ok P) N u.val b.val u.property hb
  simpa only [show (N : ℤ)-((N : ℤ)+1)= -1 by omega, sub_self,
    Int.negOnePow_zero, Units.val_one, one_smul] using h

private theorem cartierConeRaw_leftBoundary
    (z : (CD).X ((N : ℤ)-2)) (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    raw ((CD).d ((N : ℤ)-2) ((N : ℤ)-1) z) x = 0 := by
  let u := (mappingCone.fst f.dualTotalMap).1.v ((N : ℤ)-2) ((N : ℤ)-1) (by omega) z
  let v := (mappingCone.snd f.dualTotalMap).v ((N : ℤ)-2) ((N : ℤ)-2) (by omega) z
  obtain ⟨ha, hb⟩ := cartierPrimal_cycle_components f x hx
  have h1 := congrArg (fun g => g z) (mappingCone.d_fst_v f.dualTotalMap
    ((N : ℤ)-2) ((N : ℤ)-1) N (by omega) (by omega))
  have h2 := congrArg (fun g => g z) (mappingCone.d_snd_v f.dualTotalMap
    ((N : ℤ)-2) ((N : ℤ)-1) (by omega))
  change zf ((CD).d _ _ z) = -((GP).d ((N : ℤ)-1) N u) at h1
  change zs ((CD).d _ _ z) = f.dualTotalMap.f ((N : ℤ)-1) u +
    (GQ).d ((N : ℤ)-2) ((N : ℤ)-1) v at h2
  have ha' := congrArg Subtype.val ha
  have hb' := congrArg Subtype.val hb
  simp only [GradedCx.complex_d_apply, if_pos (show (1 : ℤ)+1=2 by rfl),
    Submodule.coe_zero] at ha'
  simp only [GradedCx.complex_d_apply, if_pos (show (0 : ℤ)+1=1 by rfl),
    Submodule.coe_add, Submodule.coe_zero] at hb'
  change localTotPairing P N (zf ((CD).d _ _ z)).val (xs x).val +
    localTotPairing Q ((N : ℤ)-1) (zs ((CD).d _ _ z)).val (xf x).val = 0
  rw [h1,h2]
  simp only [Submodule.coe_neg, Submodule.coe_add, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply, GradedCx.complex_d_apply,
    if_pos (show (N : ℤ)-1+1=N by omega),
    if_pos (show (N : ℤ)-2+1=(N : ℤ)-1 by omega)]
  rw [cartierTau_middle P u (xs x), cartierTau_lower Q v (xf x),
    ha', map_zero, add_zero, neg_neg]
  change localTotPairing P ((N : ℤ)-1) u.val _ +
    localTotPairing Q ((N : ℤ)-1) (f.dual.columnMap u.val) (xf x).val = 0
  rw [f.localTotPairing_naturality]
  rw [← map_add]
  have hb'' : (totT R N P (allSlots P) (allSlots_ok P)).D 0 (xs x).val +
      f.columnMap (xf x).val = 0 := by
    simpa only [add_comm] using hb'
  rw [hb'',map_zero]

private theorem cartierConeRaw_rightBoundary
    (z : (CD).X ((N : ℤ)-1)) (hz : (CD).d ((N : ℤ)-1) N z = 0)
    (x : (CP).X (-1)) : raw z ((CP).d (-1) 0 x) = 0 := by
  let a := (mappingCone.fst f.primalTotalMap).1.v (-1) 0 (by omega) x
  let b := (mappingCone.snd f.primalTotalMap).v (-1) (-1) (by omega) x
  obtain ⟨hu,hv⟩ := cartierDual_cycle_components f z hz
  have h1 := congrArg (fun g => g x)
    (mappingCone.d_fst_v f.primalTotalMap (-1) 0 1 (by omega) rfl)
  have h2 := congrArg (fun g => g x)
    (mappingCone.d_snd_v f.primalTotalMap (-1) 0 (by omega))
  change xf ((CP).d _ _ x) = -((TQ).d 0 1 a) at h1
  change xs ((CP).d _ _ x) = f.primalTotalMap.f 0 a + (TP).d (-1) 0 b at h2
  have hu' := congrArg Subtype.val hu
  have hv' := congrArg Subtype.val hv
  simp only [GradedCx.complex_d_apply, if_pos rfl, Submodule.coe_zero] at hu'
  simp only [GradedCx.complex_d_apply,
    if_pos (show (N : ℤ)-1+1=N by omega), Submodule.coe_add, Submodule.coe_zero] at hv'
  have hp := cartierTau_upper P (zf z) b
  rw [hu',map_zero,LinearMap.zero_apply] at hp
  have hq := cartierTau_middle Q (zs z) a
  change localTotPairing P N (zf z).val (xs ((CP).d _ _ x)).val +
    localTotPairing Q ((N : ℤ)-1) (zs z).val (xf ((CP).d _ _ x)).val = 0
  rw [h1,h2]
  simp only [Submodule.coe_neg, Submodule.coe_add, map_add, map_neg,
    GradedCx.complex_d_apply, if_pos (show (0 : ℤ)+1=1 by rfl),
    if_pos (show (-1 : ℤ)+1=0 by rfl)]
  rw [← hp, add_zero, ← hq]
  rw [← f.localTotPairing_naturality]
  rw [← LinearMap.add_apply, ← map_add, hv',map_zero,LinearMap.zero_apply]

/-- Explicit quotient descent uses the usual actual kernel/range homology,
not chosen complements or a new cohomology model. -/
private def cartierConeQuotientPairing :
    ((CD).sc' ((N : ℤ)-2) ((N : ℤ)-1) N).moduleCatLeftHomologyData.H →ₗ[R]
      Module.Dual R (((CP).sc' (-1) 0 1).moduleCatLeftHomologyData.H) := by
  let SD := (CD).sc' ((N : ℤ)-2) ((N : ℤ)-1) N
  let SP := (CP).sc' (-1) 0 1
  let onCycles : SD.moduleCatLeftHomologyData.K →ₗ[R]
      Module.Dual R SP.moduleCatLeftHomologyData.K :=
    LinearMap.mk₂ R (fun z x => -raw z.val x.val)
      (by intro z z' x; simp only [map_add,LinearMap.add_apply,neg_add])
      (by intro r z x; simp only [map_smul,LinearMap.smul_apply,neg_smul])
      (by intro z x x'; simp only [map_add,neg_add])
      (by intro r z x; simp only [map_smul,neg_smul])
  let rightDesc : SD.moduleCatLeftHomologyData.K →ₗ[R]
      Module.Dual R SP.moduleCatLeftHomologyData.H :=
    { toFun := fun z => (LinearMap.range SP.moduleCatToCycles).liftQ (onCycles z) (by
        rintro x ⟨b,rfl⟩
        change -raw z.val ((CP).d (-1) 0 b) = 0
        rw [cartierConeRaw_rightBoundary f z.val z.property,neg_zero])
      map_add' := by
        intro z z'; ext x; refine Submodule.Quotient.induction_on x ?_; intro x
        simp only [Submodule.liftQ_apply, onCycles, LinearMap.mk₂_apply,
          map_add, LinearMap.add_apply, neg_add]
      map_smul' := by
        intro r z; ext x; refine Submodule.Quotient.induction_on x ?_; intro x
        simp only [Submodule.liftQ_apply, onCycles, LinearMap.mk₂_apply,
          map_smul, LinearMap.smul_apply, smul_neg] }
  exact (LinearMap.range SD.moduleCatToCycles).liftQ rightDesc (by
    rintro z ⟨a,rfl⟩
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    change -raw ((CD).d ((N : ℤ)-2) ((N : ℤ)-1) a) x.val = 0
    rw [cartierConeRaw_leftBoundary f a x.val x.property,neg_zero])

private def cartierPrimalHomologyCoordinates :
    (CP).homology 0 ≃ₗ[R] ((CP).sc' (-1) 0 1).moduleCatLeftHomologyData.H :=
  ((ShortComplex.homologyMapIso ((CP).isoSc' (-1) 0 1 (by simp) (by simp))) ≪≫
    ((CP).sc' (-1) 0 1).moduleCatHomologyIso).toLinearEquiv
private def cartierDualHomologyCoordinates :
    (CD).homology ((N : ℤ)-1) ≃ₗ[R]
      ((CD).sc' ((N : ℤ)-2) ((N : ℤ)-1) N).moduleCatLeftHomologyData.H :=
  ((ShortComplex.homologyMapIso
    ((CD).isoSc' ((N : ℤ)-2) ((N : ℤ)-1) N (by simp; omega) (by simp))) ≪≫
      ((CD).sc' ((N : ℤ)-2) ((N : ℤ)-1) N).moduleCatHomologyIso).toLinearEquiv
private def cartierConeHomologyPairing :
    (CD).homology ((N : ℤ)-1) →ₗ[R] Module.Dual R ((CP).homology 0) :=
  (cartierPrimalHomologyCoordinates f).dualMap.toLinearMap.comp
    ((cartierConeQuotientPairing f).comp (cartierDualHomologyCoordinates f).toLinearMap)

private def cartierPrimalConeCycleClass (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) : (CP).homology 0 :=
  (cartierPrimalHomologyCoordinates f).symm
    (Submodule.Quotient.mk (⟨x,hx⟩ : LinearMap.ker ((CP).d 0 1).hom))
private def cartierDualConeCycleClass (z : (CD).X ((N : ℤ)-1))
    (hz : (CD).d ((N : ℤ)-1) N z = 0) : (CD).homology ((N : ℤ)-1) :=
  (cartierDualHomologyCoordinates f).symm
    (Submodule.Quotient.mk (⟨z,hz⟩ : LinearMap.ker ((CD).d ((N : ℤ)-1) N).hom))

private theorem cartierConeHomologyPairing_cycle (z : (CD).X ((N : ℤ)-1))
    (hz : (CD).d ((N : ℤ)-1) N z = 0) (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    cartierConeHomologyPairing f (cartierDualConeCycleClass f z hz)
      (cartierPrimalConeCycleClass f x hx) = -raw z x := by
  simp only [cartierConeHomologyPairing, cartierDualConeCycleClass,
    cartierPrimalConeCycleClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  rfl
end Descent

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
local macro "cartierPointData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
local notation "r" => (cartierPointData% originalPointCommonRightPolyHom) C E σ
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "CD" => originalCartierTotalDualCone C E σ

/-- Descent to the actual Mathlib homologies of the fixed original cones. -/
def originalCartierConeHomologyPairing :
    (CD).homology ((C.dimension : ℤ)-1) →ₗ[ℂ] Module.Dual ℂ ((CP).homology 0) :=
  cartierConeHomologyPairing r

def originalCartierPrimalConeCycleClass (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) : (CP).homology 0 :=
  cartierPrimalConeCycleClass r x hx

def originalCartierDualConeCycleClass (z : (CD).X ((C.dimension : ℤ)-1))
    (hz : (CD).d ((C.dimension : ℤ)-1) C.dimension z = 0) :
    (CD).homology ((C.dimension : ℤ)-1) :=
  cartierDualConeCycleClass r z hz

theorem originalCartierConeHomologyPairing_cycle
    (z : (CD).X ((C.dimension : ℤ)-1)) (hz : (CD).d ((C.dimension : ℤ)-1) C.dimension z = 0)
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    originalCartierConeHomologyPairing C E σ
      (originalCartierDualConeCycleClass C E σ z hz)
      (originalCartierPrimalConeCycleClass C E σ x hx) =
    originalCartierTotalConePairing C E σ z x :=
  cartierConeHomologyPairing_cycle r z hz x hx

theorem originalCartierTotalConePairing_leftBoundary
    (z : (CD).X ((C.dimension : ℤ)-2)) (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    originalCartierTotalConePairing C E σ
      ((CD).d ((C.dimension : ℤ)-2) ((C.dimension : ℤ)-1) z) x = 0 := by
  change -((conePair% cartierConeRawPairing) r _ x) = 0
  rw [cartierConeRaw_leftBoundary r z x hx,neg_zero]

theorem originalCartierTotalConePairing_rightBoundary
    (z : (CD).X ((C.dimension : ℤ)-1)) (hz : (CD).d ((C.dimension : ℤ)-1) C.dimension z = 0)
    (x : (CP).X (-1)) : originalCartierTotalConePairing C E σ z ((CP).d (-1) 0 x) = 0 := by
  change -((conePair% cartierConeRawPairing) r z _) = 0
  rw [cartierConeRaw_rightBoundary r z hz x,neg_zero]
end ArithCoh.Faltings.RiemannRochConstruction
