import RequestProject.Jorgenson.OmegaAdjKaehler.PointDerivationIdeal
import Mathlib.LinearAlgebra.Dual.Defs

/-! A tangent vector in actual differential coordinates gives a point
derivation. This is the construction used to turn the annihilator of the
Jacobian rows into point derivations, without assuming nondegeneracy. -/
noncomputable section
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {k A F : Type*} [CommRing k] [CommRing A] [CommRing F]
  [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F] {N : ℕ}

/-- Evaluate the coefficients of an actual Kähler differential basis and
apply the proposed tangent functional. -/
def basisPointCotangent (b : Module.Basis (Fin N) A (KaehlerDifferential k A))
    (ℓ : Module.Dual F (Fin N → F)) : KaehlerDifferential k A →ₗ[A] F where
  toFun w := ℓ (fun i => algebraMap A F (b.repr w i))
  map_add' w z := by
    simp only [map_add, Finsupp.add_apply]
    exact ℓ.map_add _ _
  map_smul' r w := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    change ℓ (algebraMap A F r • (fun i => algebraMap A F (b.repr w i))) = _
    rw [map_smul]
    exact IsScalarTower.algebraMap_smul F r _

/-- The actual point derivation associated to a Jacobian-annihilating
coordinate functional, before descending through the equation ideal. -/
def basisPointDerivation (b : Module.Basis (Fin N) A (KaehlerDifferential k A))
    (ℓ : Module.Dual F (Fin N → F)) : Derivation k A F :=
  (basisPointCotangent b ℓ).compDer (KaehlerDifferential.D k A)

lemma basisPointDerivation_apply (b : Module.Basis (Fin N) A (KaehlerDifferential k A))
    (ℓ : Module.Dual F (Fin N → F)) (a : A) :
    basisPointDerivation b ℓ a =
      ℓ (fun i => algebraMap A F (b.repr (KaehlerDifferential.D k A a) i)) := rfl

/-- On genuine coordinate differentials the proposed tangent functional
is recovered exactly, with coefficient one. -/
lemma basisPointDerivation_coordinate
    (b : Module.Basis (Fin N) A (KaehlerDifferential k A))
    (y : Fin N → A) (hy : ∀ i, b i = KaehlerDifferential.D k A (y i))
    (ℓ : Module.Dual F (Fin N → F)) (i : Fin N) :
    basisPointDerivation b ℓ (y i) = ℓ (Pi.single i 1) := by
  rw [basisPointDerivation_apply, ← hy i]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Module.Basis.repr_self, Pi.single_apply, h]

end ArithCoh.Jorgenson.OmegaAdjKaehler
