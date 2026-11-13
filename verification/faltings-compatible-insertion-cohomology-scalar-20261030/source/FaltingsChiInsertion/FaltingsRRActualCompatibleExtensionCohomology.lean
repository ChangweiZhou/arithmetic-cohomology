import FaltingsChiInsertion.CompatibleCohomologyCore
import RootTensorUnitExt
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
attribute [local irreducible] cohomologyContraction
section SixTermApplication
open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2
variable {V W Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  (d : V →ₗ[ℂ] W) (e : Q →ₗ[ℂ] W)
  {p u v k r : ℕ}
  (a : Module.Basis (Fin p) ℂ (H0 d))
  (bu : Module.Basis (Fin u) ℂ (U d e))
  (bj : Module.Basis (Fin v) ℂ (J d e))
  (ck : Module.Basis (Fin k) ℂ (middleH1 d e))
  (b : Module.Basis (Fin r) ℂ (B d))

 theorem insertion_adapted_generator :
    insertion d e
      (topLineVector a (leftCokernelBasis d e bj ck) ⊗ₜ[ℂ]
        topDetVector (quotientBasis d e bu bj)) =
      topLineVector (middleKernelBasis d e a bu) ck := by
  have hdual :
      (topCoordinate (leftCokernelBasis d e bj ck)).toLinearMap.comp
        ((rowExterior (lastRow d e)).toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior (J d e)) (TopExterior (middleH1 d e))
            (topDetVector bj))) = (topCoordinate ck).toLinearMap := by
    apply topDetVector_linearMap_ext ck
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.mk_apply, rowExterior_topDetVector _ bj ck (lastRow d e).chooseSection,
      topCoordinate_topDetVector]
  have hh := fiveTermExteriorMap_tmul (rowExterior (firstRow d e))
    (rowExterior (middleRow d e)) (rowExterior (lastRow d e))
    (topDetVector a) (topCoordinate (leftCokernelBasis d e bj ck)).toLinearMap
    (topDetVector bu) (topDetVector bj)
  have hmid := rowExterior_topDetVector (middleRow d e) bu bj (middleRow d e).chooseSection
  have hfirst := rowExterior_topDetVector (firstRow d e) a bu (firstRow d e).chooseSection
  have hi := congrArg (fun t =>
    fiveTermExteriorMap (rowExterior (firstRow d e)) (rowExterior (middleRow d e))
      (rowExterior (lastRow d e))
      ((topDetVector a ⊗ₜ[ℂ] (topCoordinate (leftCokernelBasis d e bj ck)).toLinearMap) ⊗ₜ[ℂ] t)) hmid.symm
  have ho := congrArg₂ (fun u v => u ⊗ₜ[ℂ] v) hfirst hdual
  rw [topLineVector_tmul,topLineVector_tmul]
  exact (hi.trans hh).trans ho

 theorem cohomologyContraction_product_generator :
    cohomologyContraction (middleDifferential d e)
      (topLineVector (productBasis0 d e a bu bj b) (leftBasis1 d e bj ck b)) =
      ((-1 : ℂ)^(r*u) * (-1 : ℂ)^(v*(k+r))) •
        topLineVector (middleKernelBasis d e a bu) ck := by
  rw [topLineVector_change
    (middleBasis0 d e a bu bj b) (middleBasis1 d e bj ck b)
    (productBasis0 d e a bu bj b) (leftBasis1 d e bj ck b)
    (by omega) (by omega)]
  rw [source_frame_scalar, target_frame_scalar, map_smul,
    cohomologyContraction_sections (middleDifferential d e)
      (middleKernelBasis d e a bu) ck (middleBoundaryBasis d e bj b)
      (middleBoundarySection d e) (middleCokernelSection d e)]

/-- The SAME scalar calculation on an arbitrary actual adapted generator.
Staging before chosen finBasis prevents expanding the chosen basis proof. -/
private theorem compatibleInsertion_adapted_cohomology :
    cohomologyContraction (middleDifferential d e)
      (cochainInsertion (topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
        topDetVector (quotientBasis d e bu bj))) =
      (-1 : ℂ)^(u*(v+k)+v) • insertion d e
        ((TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ (TopExterior Q)))
          (topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
            topDetVector (quotientBasis d e bu bj))) := by
  let input := topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
    topDetVector (quotientBasis d e bu bj)
  let y := topLineVector (productBasis0 d e a bu bj b) (leftBasis1 d e bj ck b)
  let z := topLineVector (middleKernelBasis d e a bu) ck
  let s0 : ℂ := (-1 : ℂ)^((v+k+r)*(u+v))
  let s1 : ℂ := (-1 : ℂ)^(r*u) * (-1 : ℂ)^(v*(k+r))
  let s2 : ℂ := (-1 : ℂ)^(u*(v+k)+v)
  have h0 := cochainInsertion_generator (leftBasis0 d a b) (leftBasis1 d e bj ck b)
    (quotientBasis d e bu bj)
  have h1 := cohomologyContraction_product_generator d e a bu bj ck b
  have hleft := cohomologyContraction_sections d a (leftCokernelBasis d e bj ck) b
    (sourceRow d).chooseSection (targetRow d).chooseSection
  have hright := insertion_adapted_generator d e a bu bj ck
  have hl :
      (TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ (TopExterior Q))) input =
      topLineVector a (leftCokernelBasis d e bj ck) ⊗ₜ[ℂ] topDetVector (quotientBasis d e bu bj) := by
    simpa only [input,TensorProduct.congr_tmul,LinearEquiv.refl_apply] using
      (congrArg (fun t => t ⊗ₜ[ℂ] topDetVector (quotientBasis d e bu bj)) hleft)
  have hr := (congrArg (insertion d e) hl).trans hright
  have hsign : s0*s1 = s2 := compatible_sign u v k r
  calc
    cohomologyContraction (middleDifferential d e) (cochainInsertion input) =
        cohomologyContraction (middleDifferential d e) (s0 • y) :=
      congrArg (cohomologyContraction (middleDifferential d e)) h0
    _ = s0 • cohomologyContraction (middleDifferential d e) y := map_smul _ _ _
    _ = s0 • (s1 • z) := congrArg (fun t => s0 • t) h1
    _ = s2 • z := by rw [smul_smul,hsign]
    _ = s2 • insertion d e
        ((TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ (TopExterior Q))) input) :=
      congrArg (fun t => s2 • t) hr.symm

/- Reconstruction is performed on the source line only; the actual
nonacyclic target is never replaced by an auxiliary line or map. -/
include a bu bj ck b in
private theorem compatibleInsertion_adapted_every
    (x : CohomologyLine V W ⊗[ℂ] TopExterior Q) :
    cohomologyContraction (middleDifferential d e) (cochainInsertion x) =
      ((-1 : ℂ)^(u*(v+k)+v)) •
        insertion d e ((TensorProduct.congr (cohomologyContraction d)
          (LinearEquiv.refl ℂ (TopExterior Q))) x) := by
  let t := topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
    topDetVector (quotientBasis d e bu bj)
  let A := (TensorProduct.congr
    (topLineCoordinate (leftBasis0 d a b) (leftBasis1 d e bj ck b))
    (topCoordinate (quotientBasis d e bu bj))).trans (TensorProduct.lid ℂ ℂ)
  have ha : A t = 1 := by
    simp only [A,t,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
      topLineCoordinate,topLineVector,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,detLineCoordinate_detLineVector,
      topCoordinate_topDetVector,TensorProduct.lid_tmul,one_smul]
  have hx : x = A x • t := by
    apply A.injective
    rw [A.map_smul,ha]
    exact (mul_one (A x)).symm
  let F := (cohomologyContraction (middleDifferential d e)).toLinearMap.comp
    (cochainInsertion (V := V) (W := W) (Q := Q)).toLinearMap
  let G := (insertion d e).toLinearMap.comp
    (TensorProduct.congr (cohomologyContraction d)
      (LinearEquiv.refl ℂ (TopExterior Q))).toLinearMap
  let c : ℂ := (-1 : ℂ)^(u*(v+k)+v)
  have hg : F t = c • G t := compatibleInsertion_adapted_cohomology d e a bu bj ck b
  calc
    F x = F (A x • t) := congrArg F hx
    _ = A x • F t := F.map_smul (A x) t
    _ = A x • (c • G t) := congrArg (fun z => A x • z) hg
    _ = c • (A x • G t) := smul_comm _ _ _
    _ = c • G (A x • t) := congrArg (fun z => c • z) (G.map_smul (A x) t).symm
    _ = c • G x := congrArg (fun z => c • G z) hx.symm

/-- The same nonacyclic contraction on every vector, with both full H1
quotients and the actual Koszul sign. -/
theorem originalCompatibleExtension_cohomology
    (x : CohomologyLine V W ⊗[ℂ] TopExterior Q) :
    cohomologyContraction (middleDifferential d e) (cochainInsertion x) =
      (-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) +
        Module.finrank ℂ (J d e)) •
      insertion d e ((TensorProduct.congr (cohomologyContraction d)
        (LinearEquiv.refl ℂ (TopExterior Q))) x) := by
  let a := Module.finBasis ℂ (H0 d)
  let bu := Module.finBasis ℂ (U d e)
  let bj := Module.finBasis ℂ (J d e)
  let ck := Module.finBasis ℂ (middleH1 d e)
  let b := Module.finBasis ℂ (B d)
  have hh := compatibleInsertion_adapted_every d e a bu bj ck b x
  have hC := (basisLength_eq_finrank (leftCokernelBasis d e bj ck)).symm
  have hs :
      (-1 : ℂ)^(Module.finrank ℂ (U d e) *
        (Module.finrank ℂ (J d e) + Module.finrank ℂ (middleH1 d e)) + Module.finrank ℂ (J d e)) =
      (-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) + Module.finrank ℂ (J d e)) := by
    rw [hC]
  exact hh.trans (congrArg (fun z : ℂ => z • insertion d e
    ((TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ (TopExterior Q))) x)) hs)

end SixTermApplication
end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
