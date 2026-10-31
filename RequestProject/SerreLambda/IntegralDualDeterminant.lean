module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import RequestProject.DRR.ReversedDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

public import RequestProject.SerreLambda.IntegralActualDualCore
public import RequestProject.SerreLambda.IntegralReversalDualCore

/-!
# Integral determinant lines of the reversed ordinary dual

The fraction-field dual is identified with the generic fibre of the actual
finite projective `R`-dual by extending forms. The dual-basis reconstruction
identity proves that these extended forms span. The determinant-ideal duality
identity then identifies the literal dual determinant lattice with the inverse
lattice, before passing to any Picard quotient.

The raw map of tensor determinant lines is tensor symmetry followed by
inverse-lattice evaluation and ordinary bidual evaluation. For the actual
negative-transpose complex `DRR.dualD`, the proposed determinant-compatible
map additionally uses `(-1)` to the generic rank of the actual differential.
The zero-differential and split contractible regressions below fix this
correction. Full naturality under arbitrary quasi-isomorphisms is a separate
obligation and is not claimed by this file.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open DRR


section SplitHarmonicRegression

variable (K : Type*) [Field K]

/-- A one-dimensional harmonic degree-zero summand plus one contractible
pair, with ordered degree-zero coordinates `(h,c)`. -/
def harmonicPairProjectionEquiv :
    TwoTermHomotopyEquiv (LinearMap.snd K K K) (0 : K →ₗ[K] PUnit) where
  hom := { f0 := LinearMap.fst K K K, f1 := 0, comm := by ext x <;> simp }
  inv := { f0 := LinearMap.inl K K K, f1 := 0, comm := by ext x <;> simp }
  homInvId := {
    h := -(LinearMap.inr K K K)
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := Subsingleton.elim _ _ }

/-- In dual coordinates the differential is the negative inclusion into the
contractible coordinate. This is the actual negative transpose of `snd`. -/
@[simp] theorem harmonicPair_dualD_evaluation (φ : Module.Dual K K) (h c : K) :
    dualD (LinearMap.snd K K K) φ (h, c) = -φ c := rfl

/-- The dual harmonic projection, expressed in the coordinates certified by
the preceding evaluation identity. Its inverse is the dual of the original
harmonic projection. -/
def harmonicPairDualProjectionEquiv :
    TwoTermHomotopyEquiv (-(LinearMap.inr K K K)) (0 : PUnit →ₗ[K] K) where
  hom := { f0 := 0, f1 := LinearMap.fst K K K, comm := by ext x <;> simp }
  inv := { f0 := 0, f1 := LinearMap.inl K K K, comm := by ext x <;> simp }
  homInvId := {
    h := LinearMap.snd K K K
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := Subsingleton.elim _ _
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }

def harmonicPairProjectionSection :
    IntegralConeSection (harmonicPairProjectionEquiv K).hom :=
  ⟨0, Subsingleton.elim _ _⟩

def harmonicPairDualInclusionSection :
    IntegralConeSection (harmonicPairDualProjectionEquiv K).inv :=
  ⟨(LinearMap.fst K K K).prod (-(LinearMap.snd K K K)), by
    ext x <;> simp [coneOut, harmonicPairDualProjectionEquiv]⟩

def harmonicPairRightBasis : Module.Basis (Fin 2) K ((K × K) × PUnit) :=
  (Module.Basis.finTwoProd K).map (LinearEquiv.prodUnique (R := K)).symm

def harmonicPairLeftBasis : Module.Basis (Fin 2) K (PUnit × (K × K)) :=
  (Module.Basis.finTwoProd K).map (LinearEquiv.uniqueProd (R := K)).symm

/-- The original projection has ordered cone matrix `diag(1,-1)`. -/
theorem harmonicPair_projection_raw :
    determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
      (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
        (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, harmonicPairRightBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    harmonicPairProjectionEquiv, harmonicPairProjectionSection, LinearEquiv.prodUnique]

/-- The reversed-dual inclusion has ordered cone matrix `[[0,-1],[1,0]]`.
Its determinant is positive; the actual cone normalization makes it negative. -/
theorem harmonicPair_dual_inclusion_raw :
    determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
      (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
        (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
        (harmonicPairDualInclusionSection K)) = 1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, harmonicPairLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    harmonicPairDualProjectionEquiv, harmonicPairDualInclusionSection, LinearEquiv.uniqueProd]

/-- The signs here are the exact exponents of the integral transport
construction, for source ranks `(2,1)` and target ranks `(1,0)`. -/
theorem harmonicPair_projection_normalized :
    (-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
          (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K)) = 1 := by
  rw [harmonicPair_projection_raw]
  simp

/-- The reversed-dual source ranks are `(0,1)` and target ranks `(1,2)`.
Together with the preceding theorem this rules out the rank-product sign. -/
theorem harmonicPair_dual_inclusion_normalized :
    (-1 : K) ^ (1 * (2 + 1)) *
      determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
          (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
          (harmonicPairDualInclusionSection K)) = -1 := by
  rw [harmonicPair_dual_inclusion_raw]
  norm_num

/-- The sign used by the corrected map is computed from the actual
surjective differential in this harmonic-plus-acyclic example. -/
theorem genericDifferentialRank_harmonicPair :
    genericDifferentialRank (K := K) (LinearMap.snd K K K) = 1 := by
  have hs : Function.Surjective ((LinearMap.snd K K K).baseChange K) :=
    LinearMap.lTensor_surjective K (fun c => ⟨(0, c), rfl⟩)
  rw [genericDifferentialRank, LinearMap.range_eq_top.mpr hs, finrank_top]
  simp [Module.finrank_tensorProduct]

/-- The explicit scalar duality square for the split harmonic-plus-acyclic
complex. Its right side is the correction from the actual differential. -/
theorem harmonicPair_duality_scalar_square :
    ((-1 : K) ^ (1 * (2 + 1)) *
      determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
          (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
          (harmonicPairDualInclusionSection K))) *
    ((-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
          (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K))) =
    (-1 : K) ^ genericDifferentialRank (K := K) (LinearMap.snd K K K) := by
  rw [harmonicPair_dual_inclusion_normalized, harmonicPair_projection_normalized,
    genericDifferentialRank_harmonicPair]
  simp

end SplitHarmonicRegression

end ArithCoh.SerreLambda
