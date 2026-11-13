import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Algebra.Pi
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
The complex coordinate split of the generic field of a prime horizontal divisor.
The field `L` is to be instantiated with the literal generic coordinate algebra.
The finite index consists of the maximal ideals of the literal tensor algebra,
not a separately supplied collection of points. Both projections to the original
spectra are retained in the scheme normalization below.
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Faltings.RiemannRochConstruction

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local instance : Algebra.FormallyUnramified K L :=
  Algebra.FormallyUnramified.of_isSeparable K L

local instance : IsReduced (ℂ ⊗[K] L) :=
  Algebra.FormallyUnramified.isReduced_of_field ℂ (ℂ ⊗[K] L)

local instance : IsArtinianRing (ℂ ⊗[K] L) :=
  IsArtinianRing.of_finite ℂ (ℂ ⊗[K] L)

/-- The components of the actual complexified generic coordinate algebra. -/
abbrev primeHorizontalPointIndex := MaximalSpectrum (ℂ ⊗[K] L)

instance primeHorizontalPointIndex_finite : Finite (primeHorizontalPointIndex K L) :=
  inferInstanceAs (Finite (MaximalSpectrum (ℂ ⊗[K] L)))

local instance (i : primeHorizontalPointIndex K L) :
    Field ((ℂ ⊗[K] L) ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal

private def primeHorizontalResidueEquiv (i : primeHorizontalPointIndex K L) :
    ((ℂ ⊗[K] L) ⧸ i.asIdeal) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ ((ℂ ⊗[K] L) ⧸ i.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- The actual reduced Artinian coordinate split, with no comparison-scalar input. -/
def primeHorizontalCoordinateSplit :
    (ℂ ⊗[K] L) ≃ₐ[ℂ] (primeHorizontalPointIndex K L → ℂ) :=
  ((IsArtinianRing.equivPi (ℂ ⊗[K] L)).restrictScalars ℂ).trans
    (AlgEquiv.piCongrRight (primeHorizontalResidueEquiv K L))

/-- The `i`-th coordinate of the actual split. -/
def primeHorizontalCoordinate (i : primeHorizontalPointIndex K L) :
    (ℂ ⊗[K] L) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : primeHorizontalPointIndex K L ↦ ℂ) i).comp
    (primeHorizontalCoordinateSplit K L).toAlgHom

/-- The field embedding obtained by restricting an actual tensor coordinate. -/
def primeHorizontalEmbedding (i : primeHorizontalPointIndex K L) : L →ₐ[K] ℂ :=
  ((primeHorizontalCoordinate K L i).restrictScalars K).comp
    Algebra.TensorProduct.includeRight

@[simp]
theorem primeHorizontalCoordinate_one_tmul (i : primeHorizontalPointIndex K L) (l : L) :
    primeHorizontalCoordinate K L i (1 ⊗ₜ[K] l) = primeHorizontalEmbedding K L i l := rfl

@[simp]
theorem primeHorizontalCoordinate_tmul_one (i : primeHorizontalPointIndex K L) (z : ℂ) :
    primeHorizontalCoordinate K L i (z ⊗ₜ[K] (1 : L)) = z := by
  simpa using (primeHorizontalCoordinate K L i).commutes z

/-- Literal evaluation normalization, including the complex scalar factor. -/
@[simp]
theorem primeHorizontalCoordinate_tmul (i : primeHorizontalPointIndex K L) (z : ℂ) (l : L) :
    primeHorizontalCoordinate K L i (z ⊗ₜ[K] l) =
      z * primeHorizontalEmbedding K L i l := by
  calc
    _ = primeHorizontalCoordinate K L i
        ((z ⊗ₜ[K] (1 : L)) * (1 ⊗ₜ[K] l)) := by simp
    _ = _ := by rw [map_mul, primeHorizontalCoordinate_tmul_one,
      primeHorizontalCoordinate_one_tmul]

@[simp]
theorem primeHorizontalCoordinateSplit_tmul (z : ℂ) (l : L)
    (i : primeHorizontalPointIndex K L) :
    primeHorizontalCoordinateSplit K L (z ⊗ₜ[K] l) i =
      z * primeHorizontalEmbedding K L i l :=
  primeHorizontalCoordinate_tmul K L i z l

/-- Distinct components give distinct embeddings; prime horizontals introduce no jets. -/
theorem primeHorizontalEmbedding_injective :
    Function.Injective (primeHorizontalEmbedding K L) := by
  classical
  intro i j h
  have hc : primeHorizontalCoordinate K L i = primeHorizontalCoordinate K L j := by
    apply Algebra.TensorProduct.ext'
    intro z l
    simp only [primeHorizontalCoordinate_tmul, h]
  by_contra hij
  obtain ⟨a, ha⟩ := (primeHorizontalCoordinateSplit K L).surjective
    (Function.update 0 i 1)
  have he := AlgHom.congr_fun hc a
  change primeHorizontalCoordinateSplit K L a i =
    primeHorizontalCoordinateSplit K L a j at he
  rw [ha] at he
  simpa [Function.update_of_ne (Ne.symm hij)] using he

/-- The finite disjoint union is the spectrum of the literal complex tensor algebra. -/
def primeHorizontalSpectrumSplit :
    (∐ fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) ≅
      Spec (CommRingCat.of (ℂ ⊗[K] L)) :=
  asIso (sigmaSpec (fun _ : primeHorizontalPointIndex K L ↦ CommRingCat.of ℂ)) ≪≫
    Scheme.Spec.mapIso (primeHorizontalCoordinateSplit K L).toRingEquiv.toCommRingCatIso.op

/-- Every coproduct component is the spectrum of the corresponding actual coordinate. -/
@[reassoc]
theorem primeHorizontalSpectrumSplit_component (i : primeHorizontalPointIndex K L) :
    Sigma.ι (fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) i ≫
        (primeHorizontalSpectrumSplit K L).hom =
      Spec.map (CommRingCat.ofHom (primeHorizontalCoordinate K L i).toRingHom) := by
  change Sigma.ι _ i ≫
      (sigmaSpec (fun _ : primeHorizontalPointIndex K L ↦ CommRingCat.of ℂ) ≫
        Spec.map (CommRingCat.ofHom (primeHorizontalCoordinateSplit K L).toRingHom)) = _
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
  rfl

/-- The actual base change of the generic prime horizontal spectrum. -/
abbrev primeHorizontalComplexScheme :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The coordinate split followed by the canonical tensor-spectrum pullback comparison. -/
def primeHorizontalPullbackSplit :
    (∐ fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) ≅
      primeHorizontalComplexScheme K L :=
  primeHorizontalSpectrumSplit K L ≪≫ (pullbackSpecIso K ℂ L).symm

/-- The point is a component of the actual pullback, not an unrelated rational point. -/
def primeHorizontalComplexPoint (i : primeHorizontalPointIndex K L) :
    Spec (CommRingCat.of ℂ) ⟶ primeHorizontalComplexScheme K L :=
  Spec.map (CommRingCat.ofHom (primeHorizontalCoordinate K L i).toRingHom) ≫
    (pullbackSpecIso K ℂ L).inv

@[reassoc]
theorem primeHorizontalPullbackSplit_component (i : primeHorizontalPointIndex K L) :
    Sigma.ι (fun _ : primeHorizontalPointIndex K L ↦ Spec (CommRingCat.of ℂ)) i ≫
        (primeHorizontalPullbackSplit K L).hom = primeHorizontalComplexPoint K L i := by
  simp only [primeHorizontalPullbackSplit, Iso.trans_hom, Iso.symm_hom,
    primeHorizontalComplexPoint, ← Category.assoc, primeHorizontalSpectrumSplit_component]

/-- The complex structure morphism of each actual component is the identity. -/
@[reassoc (attr := simp)]
theorem primeHorizontalComplexPoint_fst (i : primeHorizontalPointIndex K L) :
    primeHorizontalComplexPoint K L i ≫ pullback.fst _ _ = 𝟙 _ := by
  rw [primeHorizontalComplexPoint, Category.assoc, pullbackSpecIso_inv_fst,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  exact primeHorizontalCoordinate_tmul_one K L i z

/-- The other projection is the original generic-coordinate embedding. -/
@[reassoc (attr := simp)]
theorem primeHorizontalComplexPoint_snd (i : primeHorizontalPointIndex K L) :
    primeHorizontalComplexPoint K L i ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (primeHorizontalEmbedding K L i).toRingHom) := by
  rw [primeHorizontalComplexPoint, Category.assoc, pullbackSpecIso_inv_snd,
    ← Spec.map_comp]
  rfl

/-- The actual complex components are pairwise distinct as scheme morphisms. -/
theorem primeHorizontalComplexPoint_injective :
    Function.Injective (primeHorizontalComplexPoint K L) := by
  intro i j h
  apply primeHorizontalEmbedding_injective K L
  have hs := congrArg (fun f ↦ f ≫ pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) h
  simp only [primeHorizontalComplexPoint_snd] at hs
  have he := Spec.map_injective hs
  ext l
  exact congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of ℂ ↦ f.hom l) he

end ArithCoh.Faltings.RiemannRochConstruction
