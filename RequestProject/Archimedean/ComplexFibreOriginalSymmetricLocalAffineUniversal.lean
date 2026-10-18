import RequestProject.Archimedean.ComplexFibreOriginalSymmetricLocalAffineFactor
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Unique affine-target descent through the SAME original local quotient q_U

For the ORIGINAL Faltings affine chart B_U=U×_ℂU with
actual factor involution τ_U and genuine fixed ring
S_U=Γ(B_U,O)^τ, the source constructed the actual map
q_U:B_U→Q_U=Spec S_U. Iteration 66 has already proved
that every invariant f:B_U→Spec R factors as q_U≫fbar
for ANY commutative target ring R, without requiring
a chosen ℂ-algebra structure.

Uniqueness is not inferred from point-set surjectivity,
which does not by itself show equality of scheme morphisms.

This module proves that q_U is *left-cancellable for maps
into every affine target*: if q_U≫g=q_U≫h, then g=h,
where g,h:Q_U→Spec R are arbitrary genuine scheme maps.

The proof uses the PINNED fully faithful Spec functor:
write g=Spec.map(Spec.preimage g) and similarly for h.
The literal original q_U is B_U.isoSpec.hom followed by
Spec.map of S_U↪Γ(B_U). Cancel B_U.isoSpec to obtain
equality of the two ring maps R→S_U→Γ(B_U). Injectivity
of the actual fixed-subalgebra inclusion S_U↪Γ(B_U)
gives equality R→S_U and hence g=h via Spec.map.

Combining with existence yields the precise AFFINE-TARGET
categorical quotient property for this same real original
q_U and involution. Global glued categorical quotient
universality and all nonaffine targets remain separate M gaps.

Source candidate U; no Lean/Lake/CI or kernel receipt.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- A cancellation theorem for the SAME ACTUAL
invariant chart morphism q_U, with arbitrary affine
target and arbitrary genuine scheme morphisms g,h.
It uses faithfulness of Spec and literal subtype
injectivity of the original fixed coordinate ring. -/
theorem complexFibreOriginalSymmetricLocalAffineTarget_cancel
    {R : Type*} [CommRing R]
    (g h :
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) ⟶
          Spec (CommRingCat.of R))
    (hgh :
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ g =
        complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ h) :
    g = h := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let S := originalInvolutiveFixedSubalgebra τ
  let inc : CommRingCat.of S ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  let ψg : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage g
  let ψh : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage h
  have hgSpec :
      B.isoSpec.hom ≫ Spec.map (ψg ≫ inc) =
        B.isoSpec.hom ≫ Spec.map (ψh ≫ inc) := by
    have hg' := hgh
    change (B.isoSpec.hom ≫ Spec.map inc) ≫ g =
      (B.isoSpec.hom ≫ Spec.map inc) ≫ h at hg'
    calc
      B.isoSpec.hom ≫ Spec.map (ψg ≫ inc) =
        (B.isoSpec.hom ≫ Spec.map inc) ≫ g := by
          rw [Category.assoc, ← Spec.map_comp, Spec.map_preimage]
      _ = (B.isoSpec.hom ≫ Spec.map inc) ≫ h := hg'
      _ = B.isoSpec.hom ≫ Spec.map (ψh ≫ inc) := by
          rw [Category.assoc, ← Spec.map_comp, Spec.map_preimage]
  have hSpec : Spec.map (ψg ≫ inc) =
      Spec.map (ψh ≫ inc) := by
    have hx := congrArg
      (fun f : B ⟶ Spec (CommRingCat.of R) => B.isoSpec.inv ≫ f) hgSpec
    simpa only [← Category.assoc, B.isoSpec.inv_hom_id, Category.id_comp] using hx
  have hcoeff : ψg ≫ inc = ψh ≫ inc := Spec.map_inj.mp hSpec
  have hψ : ψg = ψh := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    have hx := congrArg (fun t : CommRingCat.of R ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U) =>
        t.hom r) hcoeff
    simpa only [CommRingCat.comp_apply] using hx
  calc
    g = Spec.map ψg := (Spec.map_preimage g).symm
    _ = Spec.map ψh := by rw [hψ]
    _ = h := Spec.map_preimage h

/-- Full **LOCAL AFFINE-TARGET** universal factorization:
there EXISTS A UNIQUE scheme map Q_U→Spec R with
q_U≫fbar=f, for the SAME original q_U and every
f:B_U→Spec R invariant under its ACTUAL scheme involution.

This is not the global quotient universal property and
does not address arbitrary nonaffine target schemes. -/
theorem complexFibreOriginalSymmetricLocalAffineTarget_existsUnique
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R))
    (hf : complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫ f = f) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ∃! g : originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) ⟶
          Spec (CommRingCat.of R),
      complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ g = f := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  refine ⟨complexFibreOriginalSymmetricLocalAffineTargetFactor
    C σ U f hf, complexFibreOriginalSymmetricLocalAffineTargetFactor_fac C σ U f hf, ?_⟩
  intro g hg
  exact complexFibreOriginalSymmetricLocalAffineTarget_cancel C σ U
    g (complexFibreOriginalSymmetricLocalAffineTargetFactor C σ U f hf)
    (hg.trans (complexFibreOriginalSymmetricLocalAffineTargetFactor_fac
      C σ U f hf).symm)

end ArithCoh.Archimedean
