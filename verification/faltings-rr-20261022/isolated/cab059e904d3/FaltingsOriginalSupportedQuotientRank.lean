import RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
import RequestProject.Faltings.OriginalSupportedUnitH0
import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import RequestProject.DRR.Divisor.AffineCommonFramesCore
import RequestProject.DRR.Divisor.AffineChartSectionsCore
import FaltingsOriginalNormInvertibleIdealCut
import Mathlib.Tactic.FieldSimp

/-! SOURCE ONLY / UNCOMPILED. Exact finite-flat rank application on the original
supported HR carriers. The existing affine chart invertibility theorem and
existing ideal-meeting-the-base theorem supply the actual generic equivalence.
No quotient rank, generic Euler equation, complex comparison, metric identity,
or isomorphism of the integral restriction with the unit is assumed.

The NormMultiplicative declarations are imported through an exact bounded
source prefix: isNoetherianRing_of_finite and exists_ideal_of_invertible.
No compiler has been run for this application or the new prefix packaging.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.Geom
open scoped TensorProduct Classical
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The original supported restriction and unit have isomorphic generic H0.
This is only a generic equivalence: the integral determinant lattices are NOT
identified, so their nontrivial norm-line degree is retained. -/
private def originalSupportedQuotientGenericUnitEquiv :
    (K ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) ≃ₗ[K]
      K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f))
        (SheafOfModules.unit E.D.ringCatSheaf) 0 := by
  apply Classical.choice
  let B := Γ(E.D, ⊤)
  let φ := baseHom (E.ι ≫ C.f)
  letI : Algebra (𝓞 K) B := φ.toAlgebra
  let L := (Scheme.Modules.pullback E.ι).obj N
  have hL : LocallyRankOne L := pullback_locallyRankOne E.ι N hN
  let a := affineCommonFrames L L hL hL
  letI := a.fintype
  let k := lineFrameCocycle a.U a.A
  let G := chartModule a.U k
  let eL : L ≅ G := (lineFrameIso a.U a.A a.cover).symm
  let P := RestrictScalars (𝓞 K) B Γ(G, ⊤)
  let eQ : HR (baseHom C.f) (restrictQuot E.ι N) 0 ≃ₗ[𝓞 K] P :=
    (originalSupportedQuotientEquiv C E N).trans
      ((ArithCoh.PNCoh.HR_linearEquiv_of_iso φ eL 0).trans
        (H0LinearEquiv φ (fun _ => rfl) G))
  let eO : HR φ (SheafOfModules.unit E.D.ringCatSheaf) 0 ≃ₗ[𝓞 K] B :=
    (H0LinearEquiv φ (fun _ => rfl) _).trans
      (((rsLinearEquiv (𝓞 K) B
        Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤)).trans
          ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl)).restrictScalars (𝓞 K))
  letI := originalSupportedUnitH0_finite C E
  letI : Module.Finite (𝓞 K) B := Module.Finite.equiv eO
  letI : Module.Invertible B (ChartSec a.U k ⊤) :=
    chartSec_invertible a.cover (fun i => (a.affine i).isCompact)
      (fun _ => IsQuasiSeparated.of_quasiSeparatedSpace _)
      (fun i j => (a.affine i).isCompact.inter_of_isOpen
        (a.affine j).isCompact (a.U i).2 (a.U j).2) k
  letI : Module.Invertible B Γ(G, ⊤) := by
    change Module.Invertible B (ChartSec a.U k ⊤)
    infer_instance
  letI : Module.Invertible B P :=
    Module.Invertible.congr (rsLinearEquiv (𝓞 K) B Γ(G, ⊤)).symm
  obtain ⟨J, r, hr, hrJ, ⟨eP⟩⟩ :=
    exists_ideal_of_invertible (R := 𝓞 K) (B := B) P
  let f : (K ⊗[𝓞 K] J) →ₗ[K] K ⊗[𝓞 K] B :=
    (J.subtype.restrictScalars (𝓞 K)).baseChange K
  have hf_injective : Function.Injective f := by
    change Function.Injective ((J.subtype.restrictScalars (𝓞 K)).lTensor K)
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (J.subtype.restrictScalars (𝓞 K)) Subtype.val_injective
  have hrK : algebraMap (𝓞 K) K r ≠ 0 := by
    intro h
    apply hr
    exact IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm)
  have hf_surjective : Function.Surjective f := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | tmul c b =>
        refine ⟨(c / algebraMap (𝓞 K) K r) ⊗ₜ[𝓞 K]
          (⟨algebraMap (𝓞 K) B r * b, J.mul_mem_right b hrJ⟩ : J), ?_⟩
        change (c / algebraMap (𝓞 K) K r) ⊗ₜ[𝓞 K] (r • b) = c ⊗ₜ[𝓞 K] b
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
        have hdiv : algebraMap (𝓞 K) K r * (c / algebraMap (𝓞 K) K r) = c := by
          field_simp [hrK]
        rw [hdiv]
    | add x y hx hy =>
        obtain ⟨x', hx'⟩ := hx
        obtain ⟨y', hy'⟩ := hy
        exact ⟨x' + y', by rw [map_add, hx', hy']⟩
  exact ⟨(LinearEquiv.baseChange (𝓞 K) K _ _
      (eQ.trans (eP.restrictScalars (𝓞 K)))).trans
    ((LinearEquiv.ofBijective f ⟨hf_injective, hf_surjective⟩).trans
      (LinearEquiv.baseChange (𝓞 K) K _ _ eO).symm)⟩

include hN in
/-- The quotient rank is exactly the rank of the SAME finite-flat support's
retained unit determinant basis. No prime-field degree convention intervenes. -/
theorem originalSupportedQuotientRank_eq_unit :
    originalHRRank C (restrictQuot E.ι N) 0 =
      (originalSupportedUnitDetData C E).rank := by
  calc
    _ = Module.finrank K (K ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) :=
      (originalSupportedQuotientGenericUnitEquiv C E N hN).finrank_eq
    _ = _ := by
      simpa only [Fintype.card_fin] using
        Module.finrank_eq_card_basis (originalSupportedUnitDetData C E).basis

local macro "nativeEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

include hN in
/-- The existing native arithmetic five-term row now gives its geometric
degree step directly, including BOTH H1 terms and without any complex δ/κ. -/
theorem originalInsertionEulerRank_unitDegree :
    ((originalHRRank C N 0 : ℝ) - originalHRRank C N 1) -
      ((originalHRRank C (twistDown E.ι N) 0 : ℝ) -
        originalHRRank C (twistDown E.ι N) 1) =
      ((originalSupportedUnitDetData C E).rank : ℝ) := by
  rw [← originalSupportedQuotientRank_eq_unit C E N hN]
  exact (nativeEuler% originalInsertionEulerRank) C E N hN

#print axioms originalSupportedQuotientRank_eq_unit
#print axioms originalInsertionEulerRank_unitDegree
end ArithCoh.Faltings.RiemannRochConstruction
