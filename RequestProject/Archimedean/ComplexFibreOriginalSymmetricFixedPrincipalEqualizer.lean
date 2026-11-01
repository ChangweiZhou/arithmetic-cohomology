import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalGeometricAgreement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedPrincipalSheafEquiv
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFixedCrossChartNaturality

/-!
# Original symmetric quotient: FULL geometric structure-sheaf EQUALIZER on D(s)

Let U be an ACTUAL affine open of the original complex curve, set
 B_U=U×_ℂU, A=Γ(B_U,O), τ=the genuine geometric factor exchange,
 S=A^τ, Q_U=Spec S.
For an arbitrary ORIGINAL invariant coefficient s∈S, the
true quotient principal D_Q(s) pulls back to the actual
scheme principal D_B(s). The original restricted involution
τ_s acts on the WHOLE sheaf-section ring
 L=Γ(D_B(s),O), not merely on closed complex points.

Earlier modules constructed:
  1. the ACTUAL geometrically q_U-induced ring map
       φ_s:S[1/s]→L (iteration 88);
  2. a canonical S-algebra equivalence
       e_s:S[1/s]≃ₐ[S] L^{τ_s} (iteration 83);
  3. the equality of the geometric φ_s with the
       genuine inclusion of e_s into L (iteration 88);
  4. whole-ring naturality of φ_s for principal refinements
       (iteration 93) and original cross-curve-affine inclusions
       (iteration 98).

A ring equivalence alone is not the precise sheaf
EQUALIZER universal property needed for gluing to nonaffine
target schemes. We now STATE AND PROVE that property on
every actual principal quotient chart:

  (i) every actual quotient section maps to a true τ_s-fixed
      regular function on D_B(s);
  (ii) conversely, EVERY fixed regular function ℓ∈L descends
       to a UNIQUE section x∈S[1/s] with φ_s(x)=ℓ.

The proof derives existence from the TRUE fixed-ring equivalence's
inverse and proves uniqueness using its injectivity. The
geometric q-induced map is used throughout; no synthetic
polynomial quotient or abstract supplied sheaf coequalizer
is introduced.

Together with the existing actual principal naturality and
global cartesian quotient-chart overlap, this is the
pointwise principal BASIS producer for constructing the
sheaf equalizer on arbitrary Q opens. The remaining step
is formal sheaf-gluing/descent of the equalizer over those
opens and comparison of the resulting local scheme maps;
this theorem does NOT claim the full global categorical quotient.

Source U, not Lean-compiled or kernel certified.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))

/-- The *actual geometrically quotient-induced* regular-section
map S[1/s]→Γ(D_B(s),O) is the equalizer of identity and
the original restricted geometric swap, on every actual
invariant quotient principal open.

No categorical-quotient axiom, sheaf equalizer premise,
or unproved source/target chart morphism appears here.
The equivalence to the literal original fixed subalgebra
is the previously constructed sheaf-localization map. -/
theorem complexFibreOriginalSymmetricFixedPrincipal_geometricEqualizer :
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let L := Γ(O.toScheme, ⊤)
    letI : Algebra ℂ A :=
      complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI : Algebra ℂ L :=
      complexFibreOriginalSymmetricNormOpenAlgebra C σ U (s : A)
    letI : Algebra A L := O.ι.appTop.hom.toAlgebra
    letI : IsScalarTower ℂ A L :=
      complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U (s : A)
    let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
    let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U (s : A)
    let S := originalInvolutiveFixedSubalgebra τA
    let T := originalInvolutiveFixedSubalgebra τL
    letI : Algebra S T :=
      (originalInvolutiveFixedAlgebraMap τA τL
        (fun b => complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
          C σ U (s : A) b)).toRingHom.toAlgebra
    let φ := complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U s
    (∀ x : Localization.Away s, τL (φ x) = φ x) ∧
    (∀ ℓ : L, τL ℓ = ℓ →
      ∃! x : Localization.Away s, φ x = ℓ) := by
  dsimp only
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
    (s : complexFibreOriginalSymmetricOrderedChartRing C σ U)
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let L := Γ(O.toScheme, ⊤)
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U (s : A)
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ A L :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U (s : A)
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U (s : A)
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τL
  letI : Algebra S T :=
    (originalInvolutiveFixedAlgebraMap τA τL
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
        C σ U (s : A))).toRingHom.toAlgebra
  let e := complexFibreOriginalSymmetricFixedPrincipalSheafEquiv C σ U s
  let φ := complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U s
  have hφ (x : Localization.Away s) : φ x = (e x : L) := by
    change (complexFibreOriginalSymmetricFixedPrincipalActualRingMap C σ U s)
      x = (e x : L)
    rw [complexFibreOriginalSymmetricFixedPrincipalActualRingMap_eq_sheaf
      C σ U s]
    rfl
  constructor
  · intro x
    rw [hφ x]
    exact (e x).property
  · intro ℓ hℓ
    refine ⟨e.symm ⟨ℓ,hℓ⟩,?_,?_⟩
    · rw [hφ]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨ℓ,hℓ⟩)
    · intro x hx
      apply e.injective
      apply Subtype.ext
      calc
        (e x : L) = φ x := (hφ x).symm
        _ = ℓ := hx
        _ = (e (e.symm ⟨ℓ,hℓ⟩) : L) := by simp

end ArithCoh.Archimedean
