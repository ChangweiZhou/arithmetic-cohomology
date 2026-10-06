module
public import RequestProject.Parshin.PrymBoundary.Supports
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
variable {R : Type*} [CommRing R]

/-- The ordered branch parameter is squared in the source node equation. -/
theorem node_equation (x c t w s : R) (hs : 2*s=1)
    (hw : w^2=(x-c)*(x-c-t)) :
    (w-(x-c-t*s))*(w+(x-c-t*s))=-(t^2*s^2) := by
  linear_combination hw+(x-c)*t*hs

theorem admissible_cover_node (z₁ z₂ t : R) (h : z₁^2-z₂^2= -t) :
    (z₁+z₂)*(z₁-z₂)= -t ∧
    (z₁+z₂)^2*(z₁-z₂)^2=t^2 := by
  constructor
  · linear_combination h
  · have he : (z₁+z₂)*(z₁-z₂)= -t := by linear_combination h
    calc _=((z₁+z₂)*(z₁-z₂))^2 := by ring
         _=t^2 := by rw [he]; ring

/-- Products of the trace-zero generators lie in the coarse node ideal. -/
theorem anti_invariant_products (u v t : R) (h : u*v= -t) (a b c d : R) :
    (a*u+b*v)*(c*u+d*v) ∈ Ideal.span {u^2,v^2,t} := by
  have hu : u^2 ∈ Ideal.span {u^2,v^2,t} := Ideal.subset_span (by simp)
  have hv : v^2 ∈ Ideal.span {u^2,v^2,t} := Ideal.subset_span (by simp)
  have ht : t ∈ Ideal.span {u^2,v^2,t} := Ideal.subset_span (by simp)
  have he : (a*u+b*v)*(c*u+d*v)=a*c*u^2+b*d*v^2-(a*d+b*c)*t := by
    linear_combination (a*d+b*c)*h
  rw [he]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu)
    (Ideal.mul_mem_left _ _ hv)) (Ideal.mul_mem_left _ _ ht)

/-- Unit factors disappear from the genuine normalized DVR valuation. -/
theorem node_thickness [IsDomain R] [IsDiscreteValuationRing R]
    (t s : R) (hs : IsUnit s) :
    IsDiscreteValuationRing.addVal R (-(t^2*s^2))=2*IsDiscreteValuationRing.addVal R t := by
  rw [AddValuation.map_neg,IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_pow,IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hs]
  simp [two_nsmul,two_mul]

/-- Functorial pullback/norm composites supplied by the geometric
realization are units when their only denominators are powers of two. -/
theorem unit_quasi_inverse {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (u : Rˣ) (hgf : ∀ x, g (f x)=(u:R) • x) (hfg : ∀ y, f (g y)=(u:R) • y) :
    Function.Bijective f := by
  constructor
  · intro x y he
    have hh := congrArg g he
    rw [hgf,hgf] at hh
    have := congrArg (fun z => (↑u⁻¹:R) • z) hh
    simpa [smul_smul] using this
  · intro y
    refine ⟨(↑u⁻¹:R) • g y,?_⟩
    rw [map_smul,hfg,smul_smul]
    simp

theorem powers_of_two_comparison {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (n : ℕ) (h2 : IsUnit (2:R))
    (hgf : ∀ x, g (f x)=(2:R)^n • x) (hfg : ∀ y, f (g y)=(2:R)^n • y) :
    Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨u,hu⟩ := h2.pow n
  refine ⟨LinearEquiv.ofBijective f (unit_quasi_inverse f g u ?_ ?_)⟩
  · simpa [hu] using hgf
  · simpa [hu] using hfg
end ArithCoh.Parshin.PrymBoundary
