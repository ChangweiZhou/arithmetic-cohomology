import RequestProject.Deligne.FRR.R08Covolume
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # R08: real places obstruct FRR's `Π_v Γ(X_v, L_v)` lattice model (worker wF2)

FRR's `FaltingsR08LevelCore.lattice` lives in `InfinitePlace K → EuclideanSpace ℂ (Fin rk)`.
* `frrR08_finrank_euclidean_lattice`: a full lattice there has `ℤ`-rank `2 rk · #S_∞`.
* `frrR08_finrank_lattice`: the lattice of a full `M ⊂ K^r` has `ℤ`-rank `r · [K : ℚ]`.
* **`frrR08_not_isZLattice_euclidean_of_isReal`**: if `K` has a real place and `r > 0`, no
  injective image of such `M` (e.g. `H⁰(X, L)`) is a full lattice in `Π_w ℂ^r`.
-/
noncomputable section
open NumberField Module
open scoped Classical

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- A full lattice in `Π_{w ∈ S_∞} ℂ^r` has `ℤ`-rank `2 r · #S_∞`. -/
theorem frrR08_finrank_euclidean_lattice
    (L : Submodule ℤ (InfinitePlace K → EuclideanSpace ℂ (Fin r))) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    finrank ℤ L = 2 * r * Fintype.card (InfinitePlace K) := by
  rw [ZLattice.rank ℝ L, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    finrank_real_of_complex, finrank_euclideanSpace_fin, smul_eq_mul]
  ring

/-- The lattice of a full `M ⊂ K^r` has `ℤ`-rank `r · [K : ℚ]`. -/
theorem frrR08_finrank_lattice (M : Submodule (𝓞 K) (Fin r → K)) [Module.Finite (𝓞 K) M]
    (hspan : Submodule.span K (M : Set (Fin r → K)) = ⊤) :
    finrank ℤ (frrR08Lattice M) = r * finrank ℚ K := by
  haveI := frrR08Lattice_discrete M hspan
  haveI := frrR08Lattice_isZLattice M hspan
  rw [ZLattice.rank ℝ]
  change finrank ℝ (Fin r → mixedEmbedding.mixedSpace K) = _
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mixedEmbedding.finrank, smul_eq_mul]

/-- **Real places obstruct the `Π_v Γ(X_v, L_v)` model.** If `K` has a real place and `r > 0`, no
injective `ℤ`-linear image of a full `M ⊂ K^r` (e.g. `H⁰(X, L)` of `O_K`-rank `r`) is a full
lattice in `Π_{w ∈ S_∞} ℂ^r`: ranks `r(r₁ + 2r₂) ≠ 2r(r₁ + r₂)`. -/
theorem frrR08_not_isZLattice_euclidean_of_isReal (hreal : 0 < InfinitePlace.nrRealPlaces K)
    (hr : 0 < r) (M : Submodule (𝓞 K) (Fin r → K)) [Module.Finite (𝓞 K) M]
    (hspan : Submodule.span K (M : Set (Fin r → K)) = ⊤)
    (j : M →ₗ[ℤ] (InfinitePlace K → EuclideanSpace ℂ (Fin r))) (hj : Function.Injective j)
    [DiscreteTopology (LinearMap.range j)] : ¬ IsZLattice ℝ (LinearMap.range j) := by
  intro hZ
  have h1 := frrR08_finrank_euclidean_lattice (LinearMap.range j)
  have h2 : finrank ℤ (LinearMap.range j) = finrank ℤ M :=
    (LinearEquiv.ofInjective j hj).finrank_eq.symm
  have h3 : finrank ℤ M = finrank ℤ (frrR08Lattice M) := by
    have hinj : Function.Injective (frrR08MixedMap K r) := by
      intro x y hxy
      funext i
      exact (mixedEmbedding_injective K) (congrFun hxy i)
    exact (Submodule.equivMapOfInjective _ hinj (M.restrictScalars ℤ)).finrank_eq
  rw [h2, h3, frrR08_finrank_lattice M hspan, ← InfinitePlace.card_add_two_mul_card_eq_rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at h1
  have : r * InfinitePlace.nrRealPlaces K = 0 := by nlinarith
  rcases Nat.mul_eq_zero.mp this with h | h <;> omega

end ArithCoh.Deligne.FRR
