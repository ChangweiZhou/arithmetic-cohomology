import RequestProject.DRR.Divisor.NormLineTensor
import FaltingsRRActualBoundaryFlagHaar
import Mathlib.LinearAlgebra.Isomorphisms

/-! SOURCE ONLY / UNCOMPILED. The two literal ideal-inclusion maps already
used inside NormMultiplicative, retaining their actual cokernels instead of
passing to Pic. This is the finite-index input for the same-chart horizontal
restriction tensor application, not yet a metrized multiplicativity claim. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Geom
open scoped Classical TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Faltings.RiemannRochConstruction

section LiteralIdealMaps
variable {B : Type} [CommRing B]
  (P : Type) [AddCommGroup P] [Module B P] [Module.Invertible B P]
  (J : Ideal B) [IsArtinianRing (B ⧸ J)]

/-- Same cokernel trivialization used in normClass_tensor, before taking its
class: flat tensoring the original inclusion has quotient P tensor B/J,
and the existing Artinian quotient trivialization identifies it with B/J. -/
def actualRRNormTensorIdealCokernelEquiv :
    ((P ⊗[B] B) ⧸ LinearMap.range (J.subtype.lTensor P)) ≃ₗ[B] B ⧸ J := by
  let π := J.mkQ.lTensor P
  have hπ : Function.Surjective π :=
    LinearMap.lTensor_surjective P (Submodule.mkQ_surjective J)
  have hex : Function.Exact (J.subtype.lTensor P) π :=
    lTensor_exact P (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J)
  let c : ((P ⊗[B] B) ⧸ LinearMap.range (J.subtype.lTensor P)) ≃ₗ[B]
      P ⊗[B] (B ⧸ J) :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp hex).symm).trans
      (π.quotKerEquivOfSurjective hπ)
  let t := Classical.choice (nonempty_quotient_tensor_equiv J P)
  exact c.trans ((TensorProduct.comm B P (B ⧸ J)).trans (t.restrictScalars B))

theorem actualRRNormTensorIdealCokernel_card :
    Nat.card ((P ⊗[B] B) ⧸ LinearMap.range (J.subtype.lTensor P)) =
      Nat.card (B ⧸ J) :=
  Nat.card_congr (actualRRNormTensorIdealCokernelEquiv P J).toEquiv

/-- The tensor inclusion is injective for exactly the reason already used
in modDet_tensor_mul: P is invertible and therefore flat over B. -/
theorem actualRRNormTensorIdeal_injective :
    Function.Injective (J.subtype.lTensor P) :=
  Module.Flat.lTensor_preserves_injective_linearMap J.subtype Subtype.val_injective
end LiteralIdealMaps

section ActualCharts
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
local instance : CompactSpace C.X := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C

/-- The SAME finite common affine frames as the existing NormLineTensor proof. -/
def actualRRNormTensorFrames := affineCommonFrames L M hL hM
local notation "a" => actualRRNormTensorFrames C L M hL hM
local instance : Fintype (a).ι := (a).fintype
local notation "V" => fun i : (a).ι => E.ι ⁻¹ᵁ (a).U i
local notation "gL" => lineFrameCocycle (a).U (a).A
local notation "gM" => lineFrameCocycle (a).U (a).B
local notation "kL" => pullbackCocycle E.ι gL
local notation "kM" => pullbackCocycle E.ι gM
local notation "kLM" => pullbackCocycle E.ι (productChartCocycle gL gM)

private theorem actualRRNormTensorCover : (⨆ i, V i) = ⊤ :=
  preimage_iSup_eq_top E.ι (a).cover
private theorem actualRRNormTensorCompact (i : (a).ι) : IsCompact (V i).1 :=
  (((a).affine i).preimage E.ι).isCompact

/-- The original restricted L chart, copied literally from curveNormLine_tensor. -/
def actualRRNormTensorLeftChart :
    (Scheme.Modules.pullback E.ι).obj L ≅ chartModule V kL :=
  (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso (a).U (a).A (a).cover).symm ≪≫
    pullbackChartIso E.ι gL (a).cover

def actualRRNormTensorRightChart :
    (Scheme.Modules.pullback E.ι).obj M ≅ chartModule V kM :=
  (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso (a).U (a).B (a).cover).symm ≪≫
    pullbackChartIso E.ι gM (a).cover

/-- The tensor chart is the ORIGINAL sheafTensorIso/chartTensorIso composite,
not a choice of Picard-class representative. -/
def actualRRNormTensorProductChart :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅ chartModule V kLM :=
  (Scheme.Modules.pullback E.ι).mapIso
    (sheafTensorIso (lineFrameIso (a).U (a).A (a).cover).symm
      (lineFrameIso (a).U (a).B (a).cover).symm ≪≫
      chartTensorIso (fun _ _ => rfl) (a).cover) ≪≫
    pullbackChartIso E.ι (productChartCocycle gL gM) (a).cover

/-- Actual multiplication of global sections, with all original frames and
base algebra maps retained. This is the same chartMulEquiv inside the
accepted normLineClass proof, now available to the pointwise determinant. -/
def actualRRNormTensorChartMultiplication :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V kL, ⊤) ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V kM, ⊤) ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V kLM, ⊤) :=
  chartMulEquiv (𝓞 K) (actualRRNormTensorCover C E L M hL hM)
    (actualRRNormTensorCompact C E L M hL hM)
    (pullbackCocycle_product_transition E.ι gL gM)

end ActualCharts
end ArithCoh.Faltings.RiemannRochConstruction
