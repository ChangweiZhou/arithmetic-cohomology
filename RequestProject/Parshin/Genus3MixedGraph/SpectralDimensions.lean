import RequestProject.Parshin.Genus3MixedGraph.SpectralDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

def sumCoordinates (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, f i
  map_add' := by intro f g; simp [Finset.sum_add_distrib]
  map_smul' := by intro r f; simp [Finset.mul_sum]

def zeroMean (n : ℕ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (sumCoordinates n)

theorem sumCoordinates_surjective (n : ℕ) (hn : 0<n) :
    Function.Surjective (sumCoordinates n) := by
  intro r
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun j => if j=i then r else 0,?_⟩
  simp [sumCoordinates]

theorem zeroMean_finrank (n : ℕ) (hn : 0<n) : Module.finrank ℝ (zeroMean n)=n-1 := by
  have h:=LinearMap.finrank_range_add_finrank_ker (sumCoordinates n)
  rw [LinearMap.range_eq_top.mpr (sumCoordinates_surjective n hn),finrank_top] at h
  simp only [Module.finrank_self,Module.finrank_pi,Module.finrank_self,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  change 1+Module.finrank ℝ (zeroMean n)=n at h
  omega

theorem a_traceless_dimension : Module.finrank ℝ (zeroMean 4)=3 := by
  exact zeroMean_finrank 4 (by norm_num)

theorem b_traceless_dimension : Module.finrank ℝ (zeroMean 8 × zeroMean 8)=14 := by
  rw [Module.finrank_prod,zeroMean_finrank 8 (by norm_num)]

theorem spectrum_dimension_sum : (14+3+3+1+2+1 : ℕ)=Fintype.card Vertex := by decide

end ArithCoh.Parshin.Genus3MixedGraph
