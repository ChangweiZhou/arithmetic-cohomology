module

public import RequestProject.SerreLambda.S3BSerreLocalMap
public import RequestProject.SerreLambda.SerreTargetFramesOmega
public import RequestProject.RelativeCanonical.ArithmeticIdealCoherence

/-! The actual signed Ext coordinate and the independent geometric target
have the same original equation, omega and L transitions. Their reconstructed
sections consequently agree, with no compatibility assumption. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom ArithCoh.Curves
namespace ArithCoh.SerreLambda

/-- A small opaque coordinate comparison, before substituting actual sheaf sections. -/
theorem serreReconstruction_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A B : M ≃ₗ[R] R) (x y a : R)
    (hxy : x = a * y) (hAB : ∀ s, A s = a * B s) :
    A.symm x = B.symm y := by
  apply A.injective
  rw [LinearEquiv.apply_symm_apply, hAB, LinearEquiv.apply_symm_apply]
  exact hxy

/-- The transpose in the conormal basis computation does not change its determinant. -/
theorem serreDet_map_transpose {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) {n : ℕ} (a : Matrix (Fin n) (Fin n) R) :
    (a.transpose.map ρ).det = ρ a.det := by
  simpa only [RingHom.mapMatrix_apply, Matrix.det_transpose] using (ρ.map_det a.transpose).symm

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed
local instance : (immersionIdealSheaf C.embedding).IsQuasicoherent :=
  arithmeticIdeal_isQuasicoherent C.toProjectiveFlatRelativeCurve
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- Literal arithmetic conormal frames compute the actual equation determinant. -/
theorem serreOriginalConormalTransition_det {V : (space (𝓞 K) C.dimension).Opens}
    (d e : SerreAffineFrameData C L hL V) :
    (frameTransitionMatrix (conormalCover C) (conormalCoordinates C)
      e.index.1 d.index.1 (C.embedding ⁻¹ᵁ V)
      (C.embedding.preimage_mono e.equations)
      (C.embedding.preimage_mono d.equations)).det =
    C.embedding.app V
      (atlasEquationMatrix C.regularImmersion d.index.1 e.index.1
        d.affine d.equations e.equations).det := by
  have hm := atlasConormalFrameTransition_eq_matrix C.regularImmersion
    d.index.1 e.index.1 d.equations e.equations
    (atlasEquationMatrix C.regularImmersion d.index.1 e.index.1
      d.affine d.equations e.equations)
    (atlasEquationMatrix_spec C.regularImmersion d.index.1 e.index.1
      d.affine d.equations e.equations)
  have hd := (congrArg Matrix.det hm).trans
    (serreDet_map_transpose (C.embedding.app V).hom
      (atlasEquationMatrix C.regularImmersion d.index.1 e.index.1
        d.affine d.equations e.equations))
  exact hd

/-- Changing every original local frame leaves the actual target section unchanged. -/
theorem s3bSerreLocalMap_independent {V : (space (𝓞 K) C.dimension).Opens}
    (d e : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    s3bSerreLocalMap C L hL d z = s3bSerreLocalMap C L hL e z := by
  let x := s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion d.index.1
    (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
    d.index.2.1 d.omega z
  let y := s3bDualCycleSourceCoordinate C.embedding L C.regularImmersion e.index.1
    (lineInverseOriginalFrame L hL e.index.2.2) e.affine e.equations e.line
    e.index.2.1 e.omega z
  let a := ((C.embedding.app V (atlasEquationMatrix C.regularImmersion
      d.index.1 e.index.1 d.affine d.equations e.equations).det *
      C.embedding.app V (omegaCoefficientTransition (𝓞 K) C.dimension V
        d.index.2.1 e.index.2.1 d.omega e.omega)) *
      lineTransition (lineInverseOriginalCoordinates L hL e.index.2.2)
        (lineInverseOriginalCoordinates L hL d.index.2.2)
        (C.embedding ⁻¹ᵁ V) e.line d.line)
  have hxy : x = a * y := s3bDualCycleSourceCoordinate_transition
    C.embedding L C.regularImmersion d.index.1 e.index.1
    (lineInverseOriginalFrame L hL d.index.2.2)
    (lineInverseOriginalFrame L hL e.index.2.2)
    d.affine d.equations e.equations d.line e.line
    d.index.2.1 e.index.2.1 d.omega e.omega z
  have hAB (s : Γ(arithmeticSerreTarget C L hL, C.embedding ⁻¹ᵁ V)) :
      (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le s =
        a * (serreTargetCoordinates C L hL e.index).e
          (C.embedding ⁻¹ᵁ V) e.preimage_le s := by
    have ht := serreTargetCoordinates_transition_on_preimage C L hL d.index e.index
      V d.omega e.omega d.preimage_le e.preimage_le s
    have hd := serreOriginalConormalTransition_det C L hL d e
    rw [hd] at ht
    exact ht
  have actualResult := serreReconstruction_eq
    ((serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le)
    ((serreTargetCoordinates C L hL e.index).e (C.embedding ⁻¹ᵁ V) e.preimage_le)
    x y a hxy hAB
  exact actualResult

/-- Arbitrary adapted target frames commute with actual restriction. -/
theorem s3bSerreLocalMap_restriction {V W : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (e : SerreAffineFrameData C L hL W) (h : W ≤ V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL)).presheaf.map
        (homOfLE h).op (s3bSerreLocalMap C L hL d z) =
      s3bSerreLocalMap C L hL e
        ((s3bDualCycleSheaf (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
          C.codimension).presheaf.map (homOfLE h).op z) :=
  (s3bSerreLocalMap_restrict C L hL d h e.affine z).trans
    (s3bSerreLocalMap_independent C L hL (d.restrict h e.affine) e _)

end ArithCoh.SerreLambda
