import RequestProject.Jorgenson.OmegaAdjKaehler.OriginalIsoJacobianBasic

/-! Required Faltings/Deligne glue: the SAME global omegaAdj isomorphism at
genuine original complex scheme points. This first receiver proves the actual
point-evaluated section-coordinate/J identity. Attachment of the finite-order
moduleSpecΓ point-fibre coordinate is a subsequent, explicit gate. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler

/-- Actual point sheaf evaluation; no section-evaluation compatibility input. -/
def originalPointEvaluation {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (W : X.Opens) (q : AffineSchemePoint f W) : Γ(X,W) →+* ℂ :=
  (W.topIso.inv ≫ q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

-- Narrow exact body of the accepted sections-isomorphism donor; importing
-- its broad divisor owner would collide with the reviewed global-e closure.
private abbrev actualIsoSections {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ≅ N) (U : X.Opens) : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(N,U) where
  toFun := φ.hom.app U
  invFun := φ.inv.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ.hom
  left_inv x := by
    change (φ.hom.app U ≫ φ.inv.app U) x = x
    rw [← Scheme.Modules.Hom.comp_app,φ.hom_inv_id]
    rfl
  right_inv x := by
    change (φ.inv.app U ≫ φ.hom.app U) x = x
    rw [← Scheme.Modules.Hom.comp_app,φ.inv_hom_id]
    rfl

private theorem whole_frame_coordinate {R V T : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
    (A : V ≃ₗ[R] R) (B : T ≃ₗ[R] R) (F : V ≃ₗ[R] T)
    (J : R) (d : T) (hgen : J • F (A.symm 1) = d) (s : V) :
    J * B (F s) = A s * B d := by
  have hs : s = A s • A.symm 1 := by
    apply A.injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  have hd := congrArg B hgen
  simp only [map_smul,smul_eq_mul] at hd
  have hb : B (F s) = A s * B (F (A.symm 1)) := by
    calc
      _ = B (F (A s • A.symm 1)) := congrArg (fun z => B (F z)) hs
      _ = _ := by rw [map_smul,map_smul,smul_eq_mul]
  rw [hb,← hd]
  ring

private theorem frameCoefficient_isUnit {R V T : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
    (A : V ≃ₗ[R] R) (B : T ≃ₗ[R] R) (F : V ≃ₗ[R] T) :
    IsUnit (B (F (A.symm 1))) := by
  let q := A.symm.trans (F.trans B)
  have h : q.symm 1 * q 1 = 1 := by
    calc
      _ = q (q.symm 1 • (1 : R)) := (q.map_smul (q.symm 1) 1).symm
      _ = 1 := by simp only [smul_eq_mul,mul_one,LinearEquiv.apply_symm_apply]
  exact ⟨⟨q 1,q.symm 1,(mul_comm _ _).trans h,h⟩,rfl⟩

private theorem framePoint_differential_ne_zero {R V T : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
    (A : V ≃ₗ[R] R) (B : T ≃ₗ[R] R) (F : V ≃ₗ[R] T)
    (J : R) (d : T) (hgen : J • F (A.symm 1) = d)
    (ε : R →+* ℂ) (hJ : ε J ≠ 0) : ε (B d) ≠ 0 := by
  have hd := congrArg (fun t => ε (B t)) hgen
  simp only [map_smul,smul_eq_mul,map_mul] at hd
  have hu := (frameCoefficient_isUnit A B F).map ε
  rw [← hd]
  exact mul_ne_zero hJ hu.ne_zero

private theorem framePoint_quotient {R V T : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
    (A : V ≃ₗ[R] R) (B : T ≃ₗ[R] R) (F : V ≃ₗ[R] T)
    (J : R) (d : T) (hgen : J • F (A.symm 1) = d)
    (ε : R →+* ℂ) (hJ : ε J ≠ 0) (s : V) :
    ε (B (F s)) / ε (B d) = ε (A s) / ε J := by
  have h := congrArg ε (whole_frame_coordinate A B F J d hgen s)
  simp only [map_mul] at h
  exact (div_eq_div_iff (framePoint_differential_ne_zero A B F J d hgen ε hJ) hJ).2
    ((mul_comm _ _).trans h)

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, fibreOpen C σ D.V))
variable (hD : (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) ≤ D.dom)
  (hc : (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
private abbrev sameOriginalComplexAlgebra : Algebra ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ),(Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)) :=
  basicJacobianNormalizationAlgebra C σ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
attribute [local instance] sameOriginalComplexAlgebra

/-- Differential of the SAME original arithmetic ambient lift. -/
abbrev originalDifferential (r : Γ(space (𝓞 K) C.dimension,D.V)) :=
  coordinateDifferentialSectionsEquiv C.toProjectiveFlatRelativeCurve σ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
    ((fibreOpen_isAffine C σ D.V D.hV).basicOpen g)
    (KaehlerDifferential.D ℂ _ (ambientToFibre C σ D.V
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r))

/-- SAME original raw adjunction coordinate, before dividing by any Jacobian. -/
abbrev originalRawCoordinate (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),(Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))) :=
  (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) (hD.trans D.dom_le_omega) s

/-- SAME global e applied to the actual section, in the genuine cotangent frame. -/
abbrev originalGlobalCoordinate (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),(Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))) :=
  (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hc
    ((omegaAdjKaehlerIso C σ hSmooth).hom.app (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) s)

/-- The arithmetic quotient-first Jacobian restricted to the SAME complex open. -/
abbrev originalJacobian (r : Γ(space (𝓞 K) C.dimension,D.V)) :=
  ambientToFibre C σ D.V (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g)))
    (ambientJacobian C D.j D.a D.hj D.ha r)

attribute [local irreducible] omegaAdjKaehlerIso

/-- Actual cotangent section coordinates preserve the WHOLE original identity. -/
def originalGlobal_jacobian_coordinates
    (r : Γ(space (𝓞 K) C.dimension,D.V))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),
      Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)) :=
  let A := (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) (hD.trans D.dom_le_omega)
  let B := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hc
  let F := actualIsoSections (omegaAdjKaehlerIso C σ hSmooth)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
  let J := originalJacobian C σ hSmooth D g hD r
  let d := originalDifferential C σ hSmooth D g hD r
  let hg := omegaAdjKaehlerIso_jacobian_generator_basic C σ hSmooth D g hD hc r
  let hg' : J • F (A.symm 1) = d := by
    dsimp only [J,F,A,d,actualIsoSections,originalJacobian,originalDifferential,
      sameOriginalComplexAlgebra]
    exact hg
  whole_frame_coordinate A B F J d hg' s

/-- Nonzero SAME original point Jacobian produces nonzero actual d(r)
coordinate, using the genuine global isomorphism and original frames. -/
def actualPoint_differential_ne_zero
    (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (r : Γ(space (𝓞 K) C.dimension,D.V))
    (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD r) ≠ 0) :=
  let A := (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) (hD.trans D.dom_le_omega)
  let B := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hc
  let F := actualIsoSections (omegaAdjKaehlerIso C σ hSmooth)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
  let J := originalJacobian C σ hSmooth D g hD r
  let d := originalDifferential C σ hSmooth D g hD r
  let hg := omegaAdjKaehlerIso_jacobian_generator_basic C σ hSmooth D g hD hc r
  let hg' : J • F (A.symm 1) = d := by
    dsimp only [J,F,A,d,actualIsoSections,originalJacobian,originalDifferential,
      sameOriginalComplexAlgebra]
    exact hg
  let ε := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
  framePoint_differential_ne_zero A B F J d hg' ε hJ

/-- SAME global e at the GENUINE scheme point, normalized by actual d(SAME
arithmetic lift), equals raw original coefficient divided by SAME original J.
The result is retained in its directly inferred, audited proposition to avoid
redundant huge type conversion. Actual finite moduleSpecΓ attachment and
absolute metric normalization are still separate explicit gates. -/
def actualPoint_omegaAdjKaehler_coefficient_div_jacobian
    (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (r : Γ(space (𝓞 K) C.dimension,D.V))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),
      Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD r) ≠ 0) :=
  let A := (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) (hD.trans D.dom_le_omega)
  let B := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) hc
  let F := actualIsoSections (omegaAdjKaehlerIso C σ hSmooth)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
  let J := originalJacobian C σ hSmooth D g hD r
  let d := originalDifferential C σ hSmooth D g hD r
  let hg := omegaAdjKaehlerIso_jacobian_generator_basic C σ hSmooth D g hD hc r
  let hg' : J • F (A.symm 1) = d := by
    dsimp only [J,F,A,d,actualIsoSections,originalJacobian,originalDifferential,
      sameOriginalComplexAlgebra]
    exact hg
  let ε := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
  framePoint_quotient A B F J d hg' ε hJ s

end ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
