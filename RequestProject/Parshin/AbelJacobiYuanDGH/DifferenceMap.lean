module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

variable {V B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B]

/-- (5.1) follows from section adjunction and the degree-zero comparison. -/
theorem difference_pullback (p : Pairing (V := V) (B := B))
    (s0 s1 : V) (W0 W1 Delta L : B)
    (h00 : p s0 s0 = -W0) (h11 : p s1 s1 = -W1)
    (h01 : p s0 s1 = Delta) (h10 : p s1 s0 = Delta)
    (hPD : L = -p (s1-s0) (s1-s0)) :
    L = (2:ℚ) • Delta+W0+W1 := by
  have h := square_sub p 1 s1 s0
  simp only [one_smul, one_pow] at h
  rw [hPD, h, h00, h11, h01, h10]
  module

theorem difference_diagonal_restriction (W : B) :
    (2:ℚ) • (-W)+W+W = 0 := by module

theorem difference_fibre_degree (deg : V →ₗ[ℚ] ℚ)
    (g : ℚ) (W1 W2 Delta L : V)
    (hL : L = W1+W2+(2:ℚ) • Delta)
    (h1 : deg W1 = 0) (h2 : deg W2 = 2*g-2) (hD : deg Delta = 1) :
    deg L = 2*g := by
  rw [hL, map_add, map_add, map_smul, h1, h2, hD]
  simp only [smul_eq_mul]
  ring

/-- Expand the actual input pairing rather than assuming the output 4gW+N.
The six adjunction/projection identities are explicit foundation-level inputs. -/
theorem difference_relative_square (p : Pairing (V := V) (B := B))
    (g : ℚ) (W1 W2 Delta L : V) (W baseN : B)
    (hsym : ∀ x y, p x y = p y x)
    (hL : L = W1+W2+(2:ℚ) • Delta)
    (h11 : p W1 W1 = 0) (h22 : p W2 W2 = baseN)
    (h12 : p W1 W2 = (2*g-2) • W)
    (h1D : p W1 Delta = W) (h2D : p W2 Delta = W)
    (hDD : p Delta Delta = -W) :
    p L L = (4*g) • W+baseN := by
  rw [hL]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hsym W2 W1, hsym Delta W1, hsym Delta W2,
    h11, h22, h12, h1D, h2D, hDD]
  module

theorem difference_genus_three (p : Pairing (V := V) (B := B))
    (W1 W2 Delta L : V) (W baseN : B)
    (hsym : ∀ x y, p x y = p y x)
    (hL : L = W1+W2+(2:ℚ) • Delta)
    (h11 : p W1 W1 = 0) (h22 : p W2 W2 = baseN)
    (h12 : p W1 W2 = (4:ℚ) • W)
    (h1D : p W1 Delta = W) (h2D : p W2 Delta = W)
    (hDD : p Delta Delta = -W) :
    p L L = (12:ℚ) • W+baseN := by
  have h := difference_relative_square p 3 W1 W2 Delta L W baseN
    hsym hL h11 h22 (by norm_num; exact h12) h1D h2D hDD
  norm_num at h
  exact h

/-- Sum of the pairwise pullbacks is the DGH fibre-power pullback class. -/
theorem dgh_fibre_power_pullback {I : Type*} [Fintype I]
    (W0 : B) (W Delta L : I → B)
    (hL : ∀ i, L i = W0+W i+(2:ℚ) • Delta i) :
    (∑ i, L i) = (Fintype.card I:ℚ) • W0+(∑ i, W i)+(2:ℚ) • (∑ i, Delta i) := by
  simp only [hL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]

end ArithCoh.Parshin.AbelJacobiYuanDGH
