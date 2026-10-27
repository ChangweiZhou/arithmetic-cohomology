import Iut.SourceFaithful.Algebra.TateFractionMorphism
import Iut.Anabelian.Genuine.Orbifold
import Iut.Cor312.ThetaData.VariableChangePoint
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! SOURCE ONLY. Transport a CONSTRUCTED Tate function-field map through the
literal original variable change. Its injectivity is derived from the
transcendental X-image, using the same original coordinate-integrality proof
pattern as DivisionChartField.coordinateMap_injective. No model equivalence
or desired original function-field embedding is assumed as an extra datum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaModelFunctionField
open WeierstrassCurve Polynomial Iut.Anabelian
variable {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- Affine original coordinate changes preserve transcendence, explicitly. -/
lemma transcendental_originalX (u : kˣ) (r : k) {x : F} (hx : Transcendental k x) :
    Transcendental k (algebraMap k F ((u : k)^2)*x+algebraMap k F r) := by
  intro h
  have hd := h.sub (isAlgebraic_algebraMap r)
  have hs := hd.smul (((u : k)^2)⁻¹)
  have hu : algebraMap k F (u : k) ≠ 0 := by
    simpa only [map_zero] using (algebraMap k F).injective.ne u.ne_zero
  apply hx
  simpa only [Algebra.smul_def,map_inv₀,map_pow,add_sub_cancel_right,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hu),one_mul] using hs

/-- Actual original-model field map. In the final original application `ψ`
is the coefficient-derived actual_functionFieldMap, not a new missing premise. -/
noncomputable def modelFunctionFieldMap (W : WeierstrassCurve k) [W.IsElliptic]
    (V : VariableChange k) (T : WeierstrassCurve k) (hV : V • W=T)
    (ψ : T.toAffine.FunctionField →ₐ[k] F) : W.toAffine.FunctionField →ₐ[k] F := by
  haveI : T.IsElliptic := hV ▸ inferInstanceAs (V • W).IsElliptic
  letI : Module.Finite k[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  let x := ψ (Genuine.xF T)
  let y := ψ (Genuine.yF T)
  let Vf := V.map (algebraMap k F)
  let Wf := W.map (algebraMap k F)
  let x0 := (Vf.u : F)^2*x+Vf.r
  let y0 := (Vf.u : F)^3*y+(Vf.u : F)^2*Vf.s*x+Vf.t
  let gT : T.toAffine.CoordinateRing →ₐ[k] F :=
    ψ.comp (IsScalarTower.toAlgHom k T.toAffine.CoordinateRing T.toAffine.FunctionField)
  have hcT : GateAKernels.TateFraction.cubicAt T x y=0 := by
    have hxg : GateAKernels.TateFraction.xGen T =
        Affine.CoordinateRing.mk T.toAffine (C (X : k[X])) := rfl
    have hyg : GateAKernels.TateFraction.yGen T =
        Affine.CoordinateRing.mk T.toAffine (X : k[X][X]) := rfl
    have hc := GateAKernels.TateFraction.cubicAt_map T gT
    rw [hxg,hyg] at hc
    simpa only [gT,x,y,AlgHom.comp_apply,IsScalarTower.toAlgHom_apply,
      Genuine.xF,Genuine.yF] using hc
  have he : Wf.toAffine.Equation x0 y0 := by
    apply (equation_vc Vf Wf x0 y0).mpr
    dsimp only [x0,y0]
    rw [vcX_of,vcY_of]
    change ((V.map (algebraMap k F)) • (W.map (algebraMap k F))).toAffine.Equation x y
    rw [map_variableChange,hV,Affine.equation_iff']
    simpa only [GateAKernels.TateFraction.cubicAt,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using hcT
  have hc0 : GateAKernels.TateFraction.cubicAt W x0 y0=0 := by
    simpa only [GateAKernels.TateFraction.cubicAt,Wf,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆]
      using (Affine.equation_iff' _ _).mp he
  let g0 : W.toAffine.CoordinateRing →ₐ[k] F :=
    AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x0) y0
      ((GateAKernels.TateFraction.eval₂_polynomial W x0 y0).trans hc0)
  have hxF : Transcendental k (Genuine.xF T) := by
    intro ha
    exact Genuine.transcendental_xG T
      (ha.algHom (IsScalarTower.toAlgHom k T.toAffine.FunctionField (Genuine.Ω T)))
  have hx : Transcendental k x := by
    intro ha
    exact hxF ((isAlgebraic_algHom_iff ψ ψ.injective).mp ha)
  have hx0 : Transcendental k x0 := by
    change Transcendental k ((Vf.u : F)^2*x+Vf.r)
    have huV : (Vf.u : F)=algebraMap k F (V.u : k) := rfl
    have hrV : Vf.r=algebraMap k F V.r := rfl
    rw [huV,hrV]
    simpa only [map_pow] using transcendental_originalX V.u V.r hx
  have hgpoly (p : k[X]) : g0 (algebraMap k[X] W.toAffine.CoordinateRing p)=aeval x0 p := by
    exact AdjoinRoot.liftAlgHom_of _ _ _ _ p
  have hg0 : Function.Injective g0 := by
    apply (RingHom.injective_iff_ker_eq_bot g0.toRingHom).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R := k[X])
    ext p
    change g0 (algebraMap k[X] W.toAffine.CoordinateRing p)=0 ↔ p=0
    rw [hgpoly]
    exact ⟨fun hp => (transcendental_iff_injective.mp hx0)
      (hp.trans (map_zero _).symm),fun hp => hp ▸ map_zero _⟩
  exact IsFractionRing.liftAlgHom (g := g0) hg0

/-- The field construction retains the LITERAL original x-coordinate map;
this is needed before any marked-fibre comparison, not merely injectivity. -/
theorem modelFunctionFieldMap_xF (W : WeierstrassCurve k) [W.IsElliptic]
    (V : VariableChange k) (T : WeierstrassCurve k) (hV : V • W=T)
    (ψ : T.toAffine.FunctionField →ₐ[k] F) :
    modelFunctionFieldMap W V T hV ψ (Genuine.xF W) =
      algebraMap k F ((V.u : k)^2)*ψ (Genuine.xF T)+algebraMap k F V.r := by
  simp only [modelFunctionFieldMap,Genuine.xF,IsFractionRing.coe_liftAlgHom,
    IsFractionRing.lift_algebraMap,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw [AdjoinRoot.liftAlgHom_mk,Polynomial.eval₂_C]
  simp only [AlgHom.coe_toRingHom,aeval_X]
  have huV : ((V.map (algebraMap k F)).u : F)=algebraMap k F (V.u : k) := rfl
  have hrV : (V.map (algebraMap k F)).r=algebraMap k F V.r := rfl
  rw [huV,hrV,map_pow]

/-- Likewise for the actual original y-coordinate, including every affine
model-change coefficient and monomial factor. -/
theorem modelFunctionFieldMap_yF (W : WeierstrassCurve k) [W.IsElliptic]
    (V : VariableChange k) (T : WeierstrassCurve k) (hV : V • W=T)
    (ψ : T.toAffine.FunctionField →ₐ[k] F) :
    modelFunctionFieldMap W V T hV ψ (Genuine.yF W) =
      algebraMap k F ((V.u : k)^3)*ψ (Genuine.yF T)+
      algebraMap k F ((V.u : k)^2*V.s)*ψ (Genuine.xF T)+algebraMap k F V.t := by
  simp only [modelFunctionFieldMap,Genuine.yF,IsFractionRing.coe_liftAlgHom,
    IsFractionRing.lift_algebraMap,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw [AdjoinRoot.liftAlgHom_mk,Polynomial.eval₂_X]
  have huV : ((V.map (algebraMap k F)).u : F)=algebraMap k F (V.u : k) := rfl
  have hsV : (V.map (algebraMap k F)).s=algebraMap k F V.s := rfl
  have htV : (V.map (algebraMap k F)).t=algebraMap k F V.t := rfl
  rw [huV,hsV,htV,map_mul,map_pow,map_pow]

end Iut.SourceFaithful.GateAFiniteThetaModelFunctionField
#print axioms Iut.SourceFaithful.GateAFiniteThetaModelFunctionField.transcendental_originalX
#print axioms Iut.SourceFaithful.GateAFiniteThetaModelFunctionField.modelFunctionFieldMap

#print axioms Iut.SourceFaithful.GateAFiniteThetaModelFunctionField.modelFunctionFieldMap_xF
#print axioms Iut.SourceFaithful.GateAFiniteThetaModelFunctionField.modelFunctionFieldMap_yF
