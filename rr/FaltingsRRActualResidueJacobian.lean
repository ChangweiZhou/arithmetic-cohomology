import FaltingsRRActualResidueFrame
import FaltingsRRActualArithmeticJacobian

/-! The actual Cartier equation and its signed residue Jacobian.
Immediate consumer: the genuine local residue/Jacobian lattice comparison,
then the minimal scalar norm in actualRRHorizontalConstant_canonical_restriction.
The derivative uses quotient-first order (dh,dg); normal-first (dg,dh) differs
by (-1)^codimension. Nonvanishing and trace-dual identification remain open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Faltings.Calculus ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
open nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- The basis is OF THE ACTUAL ideal kernel, with the previously fixed
original Cartier frame; it is not a basis of an auxiliary free module. -/
def actualResidueCartierNativeBasis (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    Module.Basis Unit Γ(C.X,W) (RingHom.ker (E.ι.app W).hom) :=
  (Module.Basis.singleton Unit Γ(C.X,W)).map
    (((ArithCoh.SerreLambda.lineInverseOriginalCoordinates (immersionIdealSheaf E.ι)
      E.cartier k.2.2).e W (hW.trans inf_le_right)).symm.trans
        (immersionIdealSectionsIso E.ι W).toLinearEquiv)

/-- Literal scalar equation of the original ideal, with its original frame. -/
def actualResidueCartierEquation (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) : Γ(C.X,W) :=
  ((actualResidueCartierNativeBasis C E k W hW) () : Γ(C.X,W))

/-- The scalar equation is the literal original ideal inclusion of the SAME
Cartier section whose inverse pairing was normalized to one. -/
theorem actualResidueCartierEquation_original_section (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    actualResidueCartierEquation C E k W hW =
      (((immersionIdealSectionsIso E.ι W).toLinearEquiv
        (actualResidueCartierGenerator C E k W hW)) : Γ(C.X,W)) := by
  simp only [actualResidueCartierEquation, actualResidueCartierNativeBasis,
    Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.trans_apply,
    actualResidueCartierGenerator]
  rfl

theorem actualResidueCartierEquation_kernel (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    RingHom.ker (E.ι.app W).hom = Ideal.span {actualResidueCartierEquation C E k W hW} :=
  originalNativeIdeal_span_of_unitBasis _ (actualResidueCartierNativeBasis C E k W hW)

theorem actualResidueCartierEquation_regular (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    actualResidueCartierEquation C E k W hW ∈ nonZeroDivisors Γ(C.X,W) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro a ha
  let b := actualResidueCartierNativeBasis C E k W hW
  have hz : a • b () = 0 := Subtype.ext (by simpa only [smul_eq_mul] using ha)
  have hr := congrArg (fun v => b.repr v ()) hz
  simpa using hr

local instance : IsClosedImmersion C.embedding := C.closed

/-- Lift the SAME actual Cartier equation by the actual affine immersion map. -/
def actualResidueAmbientEquation (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k) :
    Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1) :=
  (C.embedding.app_surjective V.1 V.2
    (actualResidueCartierEquation C E k _ hV)).choose

theorem actualResidueAmbientEquation_lifts (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k) :
    C.embedding.app V.1 (actualResidueAmbientEquation C E k V hV) =
      actualResidueCartierEquation C E k _ hV :=
  (C.embedding.app_surjective V.1 V.2 _).choose_spec

/-- The SAME produced Cartier lift gives actual square-length LCI equations
for the original finite horizontal divisor in the actual ambient affine ring. -/
theorem actualHorizontalResidueJacobian_LCIEquations (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1) :
    let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
    let g := (C.regularImmersion.equations k.1).map ρ ++
      [actualResidueAmbientEquation C E k V hV]
    RingTheory.Sequence.IsWeaklyRegular
      Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1) g ∧
      Ideal.ofList g = RingHom.ker ((E.ι ≫ C.embedding).app V.1).hom ∧
      g.length = C.dimension :=
  actualHorizontalResidue_refinedLCIChart_lift C E k.1 V hj
    (actualResidueCartierNativeBasis C E k _ hV)
    (actualResidueAmbientEquation C E k V hV)
    (actualResidueAmbientEquation_lifts C E k V hV)

/-- The quotient-first signed Jacobian does not depend on the chosen ambient
lift of the actual Cartier equation. This follows from actual ideal preservation. -/
theorem actualResidueJacobian_lift_independent (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (h h' : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1))
    (hh : C.embedding.app V.1 h = C.embedding.app V.1 h') :
    C.embedding.app V.1 (ambientJacobian C k.1 k.2.1 hj ha h) =
      C.embedding.app V.1 (ambientJacobian C k.1 k.2.1 hj ha h') := by
  have hz : C.embedding.app V.1 (h-h') = 0 := by rw [map_sub, hh, sub_self]
  have hd := ambientJacobian_mem_ker C k.1 k.2.1 V.2 hj ha hz
  simpa only [map_sub, sub_eq_zero] using hd

/-- The actual signed Jacobian scalar on the ORIGINAL horizontal divisor. -/
def actualHorizontalResidueJacobian (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1) :
    Γ(E.D, (E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
  (E.ι ≫ C.embedding).app V.1
    (ambientJacobian C k.1 k.2.1 hj ha (actualResidueAmbientEquation C E k V hV))

local instance actualJacobianAlgebra
    (W : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens) :
    Algebra (𝓞 K) Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,W) := ambientAlgebra C W

/-- Actual differential rows in quotient-first order: the SAME lifted Cartier
section followed by the ORIGINAL curve-atlas equations. -/
def actualHorizontalResidueDifferentialRows (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1) :
    Fin C.dimension → KaehlerDifferential (𝓞 K)
      Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1) :=
  fun i => (Matrix.vecCons
    (KaehlerDifferential.D (𝓞 K) _ (actualResidueAmbientEquation C E k V hV))
    (fun r => KaehlerDifferential.D (𝓞 K) _
      (residueAtlasEquationFamilyOn C k.1 hj r)))
    (finCongr C.codimension_add_one.symm i)

/-- The actual residue Jacobian is exactly the signed determinant in the
actual ambient differential basis, with coefficient fixed by the PN frame. -/
theorem actualHorizontalResidueJacobian_eq_signed_det (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1) :
    actualHorizontalResidueJacobian C E k V hV hj ha =
      (E.ι ≫ C.embedding).app V.1
        ((-1 : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)) ^ k.2.1.val *
          (ambientDifferentialBasis C V.2 k.2.1 ha).det
            (actualHorizontalResidueDifferentialRows C E k V hV hj)) := by
  unfold actualHorizontalResidueJacobian ambientJacobian
  rw [jacobianDerivation_apply, jacobianWedge, AlternatingMap.curryLeft_apply_apply,
    wedgeAlt_apply, ambientVol_eq_signed_det C V.2 k.2.1 ha]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
