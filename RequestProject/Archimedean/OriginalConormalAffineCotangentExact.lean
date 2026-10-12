module

public import RequestProject.Archimedean.ExtensionAffineConormal
public import RequestProject.Archimedean.OriginalConormalDifferentialComplex
public import RequestProject.Archimedean.SmoothPresentationCotangentSplitting
public import Mathlib.RingTheory.Extension.Cotangent.Basic

/-!
# The original affine kernel differential and the cotangent complex

On an *actual* surjective affine presentation `P.Ring → A`, the original
kernel ideal has scalar extension `A ⊗[P.Ring] P.ker`. This is the module
appearing in `originalClosedConormalAffineTensorIso`; it is not a separately
postulated conormal line.

We construct its differential using `P.cotangentEquiv` and the *actual*
`P.cotangentComplex`, prove the formula `[f] ↦ 1 ⊗ d f` on every original
kernel generator, compare it with Mathlib's universal base-change
cotangent-complex map, and transfer exactness and surjectivity.

This is the affine algebraic comparison; the additional sheaf-level
identification of `originalConormalDifferential` on ALL actual projective
charts, including the chart-to-chart cocycle, is still necessary for global
adjunction. In particular this file does NOT construct a global Mumford
section or compare Quillen metrics.

SOURCE CANDIDATE. No compilation or axiom audit was run for this change.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (P : Algebra.Extension.{0} R A)

/-- The original ideal-sheaf affine carrier, with its map arising from the
universal cotangent differential rather than from a chosen ideal frame. -/
def originalAffineKernelDifferential :
    (A ⊗[P.Ring] P.ker) →ₗ[A] P.CotangentSpace :=
  P.cotangentComplex.comp P.cotangentEquiv.toLinearMap

/-- On EVERY genuine kernel generator, this map is the differentiated
equation with coefficient one. This is the normalization required to
compare with the original geometric sheaf differential. -/
@[simp] theorem originalAffineKernelDifferential_one_tmul (x : P.ker) :
    originalAffineKernelDifferential P (1 ⊗ₜ[P.Ring] x) =
      (1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring x.1 := by
  simp only [originalAffineKernelDifferential, LinearMap.comp_apply,
    Algebra.Extension.Cotangent.cotangentEquiv_tmul, one_smul,
    Algebra.Extension.cotangentComplex_mk]

/-- The same formula for arbitrary coefficients. The change of coefficient
comes from the *actual* scalar extension, not an imposed frame law. -/
theorem originalAffineKernelDifferential_tmul (a : A) (x : P.ker) :
    originalAffineKernelDifferential P (a ⊗ₜ[P.Ring] x) =
      a • ((1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring x.1) := by
  simp only [originalAffineKernelDifferential, LinearMap.comp_apply,
    Algebra.Extension.Cotangent.cotangentEquiv_tmul,
    map_smul, Algebra.Extension.cotangentComplex_mk]

/-- Identification with the existing algebraic cotangent-complex map. It
is proved on the original kernel tensor generators; no equality of
unknown global adjunction maps is assumed. -/
theorem originalAffineKernelDifferential_eq_cotangentComplexBaseChange :
    originalAffineKernelDifferential P =
      KaehlerDifferential.cotangentComplexBaseChange R A P.Ring A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [originalAffineKernelDifferential_tmul]
  rw [KaehlerDifferential.cotangentComplexBaseChange_tmul]
  simp only [KaehlerDifferential.kerToTensor_apply]

/-- Exactness at the *ambient* cotangent term for the original affine
kernel carrier. The underlying exactness is Mathlib's established theorem
for this presentation; the bridge is the ORIGINAL kernel's scalar-extension
equivalence, rather than a new exactness hypothesis. -/
theorem originalAffineKernelDifferential_exact :
    Function.Exact (originalAffineKernelDifferential P) P.toKaehler := by
  apply (LinearMap.exact_iff).2
  calc
    (originalAffineKernelDifferential P).range = P.cotangentComplex.range := by
      apply Submodule.ext
      intro y
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨P.cotangentEquiv x, ?_⟩
        simpa only [originalAffineKernelDifferential,
          LinearMap.comp_apply] using hx
      · rintro ⟨x, hx⟩
        refine ⟨P.cotangentEquiv.symm x, ?_⟩
        simpa only [originalAffineKernelDifferential,
          LinearMap.comp_apply,
          LinearEquiv.apply_symm_apply] using hx
    _ = P.toKaehler.ker :=
      (LinearMap.exact_iff).1 P.exact_cotangentComplex_toKaehler

/-- The second affine differential is genuinely surjective for the
surjection constituting the original extension. -/
theorem originalAffineKaehlerProjection_surjective :
    Function.Surjective P.toKaehler :=
  P.toKaehler_surjective

/-- The original affine kernel differential is killed by the actual
cotangent projection, by exactness rather than by a new relation. -/
theorem originalAffineKernelDifferential_projection_zero :
    P.toKaehler.comp (originalAffineKernelDifferential P) = 0 := by
  apply LinearMap.ext
  intro x
  have hx : (originalAffineKernelDifferential P) x ∈ P.toKaehler.ker := by
    rw [← (LinearMap.exact_iff).1 (originalAffineKernelDifferential_exact P)]
    exact ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

/-- Smoothness of the original quotient and ambient presentation upgrades
middle exactness to injectivity of the genuine conormal differential. The
splitting used here is the one already produced by formal smoothness,
NOT a supplied splitting or an assumed injectivity hypothesis. -/
theorem originalAffineKernelDifferential_injective_of_smooth
    [Algebra.FormallySmooth R P.Ring] [Algebra.FormallySmooth R A] :
    Function.Injective (originalAffineKernelDifferential P) := by
  intro x y hxy
  apply P.cotangentEquiv.injective
  change P.cotangentComplex (P.cotangentEquiv x) =
    P.cotangentComplex (P.cotangentEquiv y) at hxy
  have h := congrArg (smoothPresentationCotangentEquiv P) hxy
  rw [smoothPresentationCotangentEquiv_cotangent,
    smoothPresentationCotangentEquiv_cotangent] at h
  exact congrArg Prod.fst h

/-- Full short-exact affine cotangent sequence for an original smooth
surjective presentation: injectivity at the conormal, exactness at
ambient differentials, surjectivity onto the quotient differentials. -/
theorem originalAffineKernelDifferential_shortExact_of_smooth
    [Algebra.FormallySmooth R P.Ring] [Algebra.FormallySmooth R A] :
    Function.Injective (originalAffineKernelDifferential P) ∧
      Function.Exact (originalAffineKernelDifferential P) P.toKaehler ∧
      Function.Surjective P.toKaehler :=
  ⟨originalAffineKernelDifferential_injective_of_smooth P,
    originalAffineKernelDifferential_exact P,
    originalAffineKaehlerProjection_surjective P⟩

end ArithCoh.Archimedean
