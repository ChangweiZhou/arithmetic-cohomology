module

public import RequestProject.SerreLambda.S3BSerreCycleMap
public import RequestProject.PNSerreDuality.S3BDualColumnSign

/-! The prescribed total-column sign cancels the actual Ext-frame reversal.
The consumer is the original global cycle projection, evaluated on the
original equation generator in the original line and omega frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

section Rings
variable {B : Type} [CommRing B] {c : ℕ}

theorem equationExtSignedBaseEquiv_column_normalized
    (N : ℕ) (hc : c + 1 = N) (f : Fin c → B)
    (hf : RegularEquationFamily c f) (I : Ideal B) (hfI : familyIdeal f = I)
    (e : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) c) :
    equationExtSignedBaseEquiv f hf I hfI ((s3bDualColumnSign N c : ℤ) • e) =
      equationExtQuotientAtIdeal f hf I hfI e := by
  rw [map_zsmul]
  change (s3bDualColumnSign N c : ℤ) • (equationExtModuleFrameAtIdeal f hf I hfI).hom e = _
  rw [equationExtModuleFrameAtIdeal_apply, zsmul_eq_mul,
    s3bDualColumnSign_codimension_cast (B ⧸ I) N c hc, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem equationExtSignedBaseEquiv_comp_column_normalized
    (N : ℕ) (hc : c + 1 = N) (f : Fin c → B)
    (hf : RegularEquationFamily c f) (I : Ideal B) (hfI : familyIdeal f = I)
    {Z : Type} [AddCommGroup Z] [Module B Z]
    (a : Z →ₗ[B] Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) c) (z : Z) :
    equationExtSignedBaseEquiv f hf I hfI (a ((s3bDualColumnSign N c : ℤ) • z)) =
      equationExtQuotientAtIdeal f hf I hfI (a z) := by
  rw [map_zsmul]
  exact equationExtSignedBaseEquiv_column_normalized N hc f hf I hfI (a z)

end Rings

section Cycles
variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
  (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
  [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
  {c : ℕ} (A : RegularImmersionAtlas i c)

theorem s3bDualCycleQuotientCoordinate_column_normalized (hc : c + 1 = N)
    (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleQuotientCoordinate i L A j t hV hj hL a ha
      ((s3bDualColumnSign N c : ℤ) • z) =
      equationExtQuotientAtIdeal (atlasEquationFamilyOn A j hj)
        (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
        (atlasEquationFamilyOn_ideal A j hV hj)
        (framedExtEquiv (RingHom.ker (i.app V).hom)
          (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) c
          (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a ha c z)) := by
  have actualResult := equationExtSignedBaseEquiv_comp_column_normalized N hc
    (atlasEquationFamilyOn A j hj) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A j hV hj)
    ((framedExtEquiv (RingHom.ker (i.app V).hom)
      (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) c).toLinearMap.comp
      (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a ha c)) z
  exact actualResult

theorem s3bDualCycleSourceCoordinate_column_generator (hc : c + 1 = N)
    (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V))
    (hz : framedExtEquiv (RingHom.ker (i.app V).hom)
      (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) c
      (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a ha c z) =
        equationExtGeneratorAtIdeal (atlasEquationFamilyOn A j hj)
          (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
          (atlasEquationFamilyOn_ideal A j hV hj)) :
    s3bDualCycleSourceCoordinate i L A j t hV hj hL a ha
      ((s3bDualColumnSign N c : ℤ) • z) = 1 := by
  rw [s3bDualCycleSourceCoordinate_apply,
    s3bDualCycleQuotientCoordinate_column_normalized i L A hc j t hV hj hL a ha,
    hz, equationExtQuotientAtIdeal_generator, map_one]

end Cycles

section Arithmetic
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
local instance : IsClosedImmersion C.embedding := C.closed

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The actual global projection sends the normalized original equation
generator to coefficient one in the original geometric target frame. -/
theorem s3bSerreCycleMap_column_generator
    {V : (space (𝓞 K) C.dimension).Opens} (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V))
    (hz : framedExtEquiv (RingHom.ker (C.embedding.app V).hom)
      (sourceLineCoefficientFrame C.embedding L
        (lineInverseOriginalFrame L hL d.index.2.2) V d.affine d.line)
      (omegaCoefficientFrame (𝓞 K) C.dimension V d.index.2.1 d.omega) C.codimension
      (s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        V d.affine d.index.2.1 d.omega C.codimension z) =
      equationExtGeneratorAtIdeal (atlasEquationFamilyOn C.regularImmersion d.index.1 d.equations)
        (atlasEquationFamilyOn_regular C.regularImmersion d.index.1 d.affine d.equations)
        (RingHom.ker (C.embedding.app V).hom)
        (atlasEquationFamilyOn_ideal C.regularImmersion d.index.1 d.affine d.equations)) :
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      ((s3bSerreCycleMap C L hL).app V
        ((s3bDualColumnSign C.dimension C.codimension : ℤ) • z)) = 1 := by
  rw [s3bSerreCycleMap_coordinate]
  exact s3bDualCycleSourceCoordinate_column_generator C.embedding L C.regularImmersion
    C.codimension_add_one d.index.1 (lineInverseOriginalFrame L hL d.index.2.2)
    d.affine d.equations d.line d.index.2.1 d.omega z hz

end Arithmetic
end ArithCoh.SerreLambda
