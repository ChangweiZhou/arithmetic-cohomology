import GateAFiniteThetaModelFunctionField
import ActualOriginalThetaDivisionChartFieldEquiv

/-! Generic coordinate transport only; no original D or native-source objects. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open GateAFiniteThetaModelFunctionField
section CoordinateTransport
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]

/-- Restrict the derived original-model FIELD map to actual source-coordinate
fractions, proving its range and injection rather than assuming either. -/
theorem exists_modelCoordinateMap (W : WeierstrassCurve k) [W.IsElliptic]
    (V : VariableChange k) (T : WeierstrassCurve k) (hV : V • W=T)
    (gT : T.toAffine.CoordinateRing →ₐ[k] R) (hgT : Function.Injective gT) :
    ∃ g : W.toAffine.CoordinateRing →ₐ[k] R, Function.Injective g ∧
      g (GateAKernels.TateFraction.xGen W) =
        algebraMap k R ((V.u : k)^2)*gT (GateAKernels.TateFraction.xGen T)+algebraMap k R V.r ∧
      g (GateAKernels.TateFraction.yGen W) =
        algebraMap k R ((V.u : k)^3)*gT (GateAKernels.TateFraction.yGen T)+
        algebraMap k R ((V.u : k)^2*V.s)*gT (GateAKernels.TateFraction.xGen T)+algebraMap k R V.t := by
  haveI : T.IsElliptic := hV ▸ inferInstanceAs (V • W).IsElliptic
  let F := FractionRing R
  let φ : R →ₐ[k] F := IsScalarTower.toAlgHom k R F
  have hφ : Function.Injective φ := IsFractionRing.injective R F
  let ψT : T.toAffine.FunctionField →ₐ[k] F :=
    IsFractionRing.liftAlgHom (g := φ.comp gT) (hφ.comp hgT)
  let ψE := modelFunctionFieldMap W V T hV ψT
  let x := gT (GateAKernels.TateFraction.xGen T)
  let y := gT (GateAKernels.TateFraction.yGen T)
  let x0 := algebraMap k R ((V.u : k)^2)*x+algebraMap k R V.r
  let y0 := algebraMap k R ((V.u : k)^3)*y+
    algebraMap k R ((V.u : k)^2*V.s)*x+algebraMap k R V.t
  have hxgT : GateAKernels.TateFraction.xGen T =
      Affine.CoordinateRing.mk T.toAffine (Polynomial.C (Polynomial.X : k[X])) := rfl
  have hygT : GateAKernels.TateFraction.yGen T =
      Affine.CoordinateRing.mk T.toAffine (Polynomial.X : k[X][X]) := rfl
  have hxgW : GateAKernels.TateFraction.xGen W =
      Affine.CoordinateRing.mk W.toAffine (Polynomial.C (Polynomial.X : k[X])) := rfl
  have hygW : GateAKernels.TateFraction.yGen W =
      Affine.CoordinateRing.mk W.toAffine (Polynomial.X : k[X][X]) := rfl
  have hxT : ψT (xF T)=φ x := by
    simp only [ψT,x,xF,IsFractionRing.coe_liftAlgHom,IsFractionRing.lift_algebraMap,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,RingHom.coe_coe,
      AlgHom.comp_apply,IsScalarTower.toAlgHom_apply,hxgT]
  have hyT : ψT (yF T)=φ y := by
    simp only [ψT,y,yF,IsFractionRing.coe_liftAlgHom,IsFractionRing.lift_algebraMap,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,RingHom.coe_coe,
      AlgHom.comp_apply,IsScalarTower.toAlgHom_apply,hygT]
  have hx0 : φ x0=ψE (xF W) := by
    rw [modelFunctionFieldMap_xF,hxT]
    simp only [x0,map_add,map_mul,AlgHom.commutes]
  have hy0 : φ y0=ψE (yF W) := by
    rw [modelFunctionFieldMap_yF,hxT,hyT]
    simp only [y0,map_add,map_mul,AlgHom.commutes]
  have hR : GateAKernels.TateFraction.cubicAt W x0 y0=0 := by
    apply hφ
    simp only [GateAKernels.TateFraction.cubicAt,map_sub,map_add,map_mul,map_pow,
      AlgHom.commutes,map_zero]
    rw [hx0,hy0]
    have hc := GateAKernels.TateFraction.cubicAt_map W
      (ψE.comp (IsScalarTower.toAlgHom k W.toAffine.CoordinateRing W.toAffine.FunctionField))
    rw [hxgW,hygW] at hc
    simpa only [GateAKernels.TateFraction.cubicAt,AlgHom.comp_apply,
      IsScalarTower.toAlgHom_apply,xF,yF] using hc
  let g := GateAKernels.TateFraction.liftPoint W x0 y0 hR
  let eW : W.toAffine.CoordinateRing →ₐ[k] W.toAffine.FunctionField :=
    IsScalarTower.toAlgHom k W.toAffine.CoordinateRing W.toAffine.FunctionField
  have hs : φ.comp g=ψE.comp eW := by
    apply GateAKernels.TateFraction.algHom_ext W
    · change φ (g (GateAKernels.TateFraction.xGen W)) = ψE (eW (GateAKernels.TateFraction.xGen W))
      have he : eW (GateAKernels.TateFraction.xGen W) = xF W := rfl
      exact (congrArg φ (GateAKernels.TateFraction.liftPoint_xGen W x0 y0 hR)).trans
        (hx0.trans (congrArg ψE he.symm))
    · change φ (g (GateAKernels.TateFraction.yGen W)) = ψE (eW (GateAKernels.TateFraction.yGen W))
      have he : eW (GateAKernels.TateFraction.yGen W) = yF W := rfl
      exact (congrArg φ (GateAKernels.TateFraction.liftPoint_yGen W x0 y0 hR)).trans
        (hy0.trans (congrArg ψE he.symm))
  refine ⟨g,?_,?_,?_⟩
  · intro a b hab
    have he := congrArg φ hab
    change (φ.comp g) a=(φ.comp g) b at he
    rw [hs] at he
    exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)
      (ψE.injective he)
  · exact GateAKernels.TateFraction.liftPoint_xGen W x0 y0 hR
  · exact GateAKernels.TateFraction.liftPoint_yGen W x0 y0 hR
/-- Extend the SAME constructed source-coordinate map and use the ORIGINAL
marked field equivalence. This prevents independently chosen field and ring
maps in later normalization/marked-fibre assembly. -/
def coordinateFieldMap (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g) :
    QFieldX E n →ₐ[k] FractionRing R :=
  (IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom k R (FractionRing R)).comp g)
    ((IsFractionRing.injective R (FractionRing R)).comp hg)).comp
      (ActualOriginalThetaDivisionChartFieldEquiv.markedFieldEquiv E n).symm.toAlgHom

/-- Literal x(Q) image for that SAME map. -/
theorem coordinateFieldMap_x (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g) :
    coordinateFieldMap E n g hg (ActualOriginalThetaDivisionChartField.divisionX E n) =
      algebraMap R (FractionRing R) (g (GateAKernels.TateFraction.xGen E)) := by
  have hxg : GateAKernels.TateFraction.xGen E =
      Affine.CoordinateRing.mk E.toAffine (Polynomial.C (Polynomial.X : k[X])) := rfl
  rw [← ActualOriginalThetaDivisionChartFieldEquiv.markedFieldEquiv_x]
  simp only [coordinateFieldMap,AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe,
    AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,xF,IsFractionRing.coe_liftAlgHom,
    IsFractionRing.lift_algebraMap,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    RingHom.coe_coe,IsScalarTower.toAlgHom_apply,hxg]

/-- Literal y(Q) image, without losing the original model-change factors. -/
theorem coordinateFieldMap_y (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g) :
    coordinateFieldMap E n g hg (ActualOriginalThetaDivisionChartField.divisionY E n) =
      algebraMap R (FractionRing R) (g (GateAKernels.TateFraction.yGen E)) := by
  have hyg : GateAKernels.TateFraction.yGen E =
      Affine.CoordinateRing.mk E.toAffine (Polynomial.X : k[X][X]) := rfl
  rw [← ActualOriginalThetaDivisionChartFieldEquiv.markedFieldEquiv_y]
  simp only [coordinateFieldMap,AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe,
    AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,yF,IsFractionRing.coe_liftAlgHom,
    IsFractionRing.lift_algebraMap,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    RingHom.coe_coe,IsScalarTower.toAlgHom_apply,hyg]

/-- The whole ORIGINAL coordinate algebra commutes, not only its generators. -/
theorem coordinateFieldMap_coordinate (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g)
    (a : E.toAffine.CoordinateRing) :
    coordinateFieldMap E n g hg (ActualOriginalThetaDivisionChartField.coordinateMap E n a) =
      algebraMap R (FractionRing R) (g a) := by
  have h : (coordinateFieldMap E n g hg).comp
      (ActualOriginalThetaDivisionChartField.coordinateMap E n) =
      (IsScalarTower.toAlgHom k R (FractionRing R)).comp g := by
    apply GateAKernels.TateFraction.algHom_ext E
    · have hxg : GateAKernels.TateFraction.xGen E =
          Affine.CoordinateRing.mk E.toAffine (Polynomial.C (Polynomial.X : k[X])) := rfl
      simp only [AlgHom.comp_apply,IsScalarTower.toAlgHom_apply]
      rw [hxg,ActualOriginalThetaDivisionChartField.coordinateMap_x]
      simpa only [hxg] using coordinateFieldMap_x E n g hg
    · have hyg : GateAKernels.TateFraction.yGen E =
          Affine.CoordinateRing.mk E.toAffine (Polynomial.X : k[X][X]) := rfl
      simp only [AlgHom.comp_apply,IsScalarTower.toAlgHom_apply]
      rw [hyg,ActualOriginalThetaDivisionChartField.coordinateMap_y]
      simpa only [hyg] using coordinateFieldMap_y E n g hg
  exact AlgHom.congr_fun h a

end CoordinateTransport

end Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.exists_modelCoordinateMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.coordinateFieldMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.coordinateFieldMap_x
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.coordinateFieldMap_y
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.coordinateFieldMap_coordinate
