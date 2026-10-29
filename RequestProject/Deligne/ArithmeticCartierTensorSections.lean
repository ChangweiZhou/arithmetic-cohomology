import RequestProject.DRR.Divisor.NormLineChartCore
import RequestProject.DRR.Divisor.AffineCommonFramesCore
import RequestProject.DRR.Divisor.PullbackChartCore
import RequestProject.RelativeCanonical.ChartTensor
import RequestProject.Mumford.OriginalS6DivisorH0ChartCore
import RequestProject.ClosedImmersion.ProjectivePushforward

/-! Actual finite-divisor section multiplication for Deligne6.1/7.1.
This exports the existing geometric tensor arrow used internally by the
class-level NormLineTensor proof, on literal original section modules.
No tensor/sheaf/H0 equivalence or determinant map is supplied as a premise.
Frame independence and the global determinant norm map remain separate. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Mumford.OriginalS6Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig

/-- The actual product of global sections, using a common ORIGINAL geometric
frame atlas for L and M and its produced actual tensor/pullback sheaf maps. -/
def arithmeticCartierTensorSectionsOn (L M : C.X.Modules) (a : AffineCommonFrames L M) :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤) ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M), ⊤) := by
  haveI := a.fintype
  let gL := lineFrameCocycle a.U a.A
  let gM := lineFrameCocycle a.U a.B
  let V : a.ι → E.D.Opens := fun i => E.ι ⁻¹ᵁ a.U i
  have hcov : (⨆ i, V i) = ⊤ := preimage_iSup_eq_top E.ι a.cover
  have hV : ∀ i, IsCompact (V i).1 := fun i => ((a.affine i).preimage E.ι).isCompact
  let fL : (Scheme.Modules.pullback E.ι).obj L ≅ chartModule V (pullbackCocycle E.ι gL) :=
    (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.A a.cover).symm ≪≫
      pullbackChartIso E.ι gL a.cover
  let fM : (Scheme.Modules.pullback E.ι).obj M ≅ chartModule V (pullbackCocycle E.ι gM) :=
    (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.B a.cover).symm ≪≫
      pullbackChartIso E.ι gM a.cover
  let fLM : (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅
      chartModule V (pullbackCocycle E.ι (productChartCocycle gL gM)) :=
    (Scheme.Modules.pullback E.ι).mapIso
      (sheafTensorIso (lineFrameIso a.U a.A a.cover).symm (lineFrameIso a.U a.B a.cover).symm ≪≫
        chartTensorIso (fun _ _ => rfl) a.cover) ≪≫
      pullbackChartIso E.ι (productChartCocycle gL gM) a.cover
  exact (TensorProduct.congr
    (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) fL)
    (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) fM)).trans
      ((chartMulEquiv (𝓞 K) hcov hV (pullbackCocycle_product_transition E.ι gL gM)).trans
        (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) fLM).symm)

/-- The original coefficient sheaves produce the finite common frames; no
chart presentation or multiplication isomorphism is supplied by a caller. -/
def arithmeticCartierTensorSections (L M : C.X.Modules) (hL : LocallyRankOne L)
    (hM : LocallyRankOne M) :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤) ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M), ⊤) := by
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
  exact arithmeticCartierTensorSectionsOn C E L M (affineCommonFrames L M hL hM)

/-- The same multiplication lands in the ORIGINAL degree-zero cohomology
receiver, through the accepted actual H0/global-section comparison. -/
def arithmeticCartierTensorToH0 (L M : C.X.Modules) (hL : LocallyRankOne L)
    (hM : LocallyRankOne M) :
    (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) ≃ₗ[𝓞 K]
    HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0 :=
  ((arithmeticCartierTensorSections C E L M hL hM).restrictScalars (𝓞 K)).trans
    (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) _).symm

/-- Exact receiver triangle: the original cohomology map is the constructed
actual section multiplication, not an independently chosen H0 identification. -/
theorem arithmeticCartierTensorToH0_sections (L M : C.X.Modules) (hL : LocallyRankOne L)
    (hM : LocallyRankOne M) :
    (arithmeticCartierTensorToH0 C E L M hL hM).trans
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M))) =
      (arithmeticCartierTensorSections C E L M hL hM).restrictScalars (𝓞 K) := by
  apply LinearEquiv.ext
  intro x
  exact (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M))).apply_symm_apply _

end ArithCoh.Deligne
