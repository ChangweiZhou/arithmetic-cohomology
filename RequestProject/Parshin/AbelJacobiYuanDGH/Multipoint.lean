module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

variable {V B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B]

/-- Split an arbitrary double sum into diagonal and both triangular halves. -/
theorem double_sum_triangle {I : Type*} [Fintype I] [LinearOrder I]
    (f : I → I → B) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i)+
      ∑ i, ∑ j, if i < j then f i j+f j i else 0 := by
  classical
  have hp (i j : I) : f i j = (if i = j then f i i else 0)+
      (if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  have hd : (∑ i, ∑ j, if i = j then f i i else 0) = ∑ i, f i i := by simp
  have hl : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f j i else 0 := by rw [Finset.sum_comm]
  have hu (i j : I) : (if i < j then f i j+f j i else 0) =
      (if i < j then f i j else 0)+(if i < j then f j i else 0) := by
    split_ifs <;> simp
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i i else 0)+
        (if i < j then f i j else 0)+(if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hp i j
    _ = (∑ i, f i i)+(∑ i, ∑ j, if i < j then f i j else 0)+
        (∑ i, ∑ j, if i < j then f j i else 0) := by
      simp only [Finset.sum_add_distrib]
      rw [hd, hl]
    _ = _ := by
      simp only [hu, Finset.sum_add_distrib]
      abel

/-- Unordered-pair version of (3.1), derived from the full bilinear square.
Section adjunction and the degree-zero comparison are the explicit geometric inputs. -/
theorem multipoint_theta {I : Type*} [Fintype I] [LinearOrder I]
    (p : Pairing (V := V) (B := B)) (deg : V →ₗ[ℚ] ℚ)
    (theta : V → B) (s : I → V) (n : I → ℚ)
    (W : I → B) (Delta : I → I → B)
    (hdeg : ∀ i, deg (s i) = 1) (hn : ∑ i, n i = 0)
    (hPD : ∀ D, deg D = 0 → theta D = -p D D)
    (hdiag : ∀ i, p (s i) (s i) = -W i)
    (hmixed : ∀ i j, i < j → p (s i) (s j) = Delta i j)
    (hsym : ∀ x y, p x y = p y x) :
    theta (∑ i, n i • s i) =
      (∑ i, (n i)^2 • W i)-
      (2:ℚ) • (∑ i, ∑ j, if i < j then (n i*n j) • Delta i j else 0) := by
  classical
  rw [zero_sum_theta_expansion p deg theta s n hdeg hn hPD, double_sum_triangle]
  have hd : (∑ i, (n i*n i) • p (s i) (s i)) = -∑ i, (n i)^2 • W i := by
    simp only [hdiag, smul_neg, ← pow_two, Finset.sum_neg_distrib]
  have hc : (∑ i, ∑ j, if i < j then
      (n i*n j) • p (s i) (s j)+(n j*n i) • p (s j) (s i) else 0) =
      (2:ℚ) • (∑ i, ∑ j, if i < j then (n i*n j) • Delta i j else 0) := by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [h, ite_true, hsym (s j) (s i), hmixed i j h]
      module
    · simp [h]
  rw [hd, hc]
  module

/-- (3.2): the full mixed Poincare pairing, including off-diagonal terms. -/
theorem multipoint_bilinear {I : Type*} [Fintype I] [LinearOrder I]
    (p : Pairing (V := V) (B := B)) (s : I → V) (n m : I → ℚ)
    (W : I → B) (Delta : I → I → B)
    (hdiag : ∀ i, p (s i) (s i) = -W i)
    (hmixed : ∀ i j, i < j → p (s i) (s j) = Delta i j)
    (hsym : ∀ x y, p x y = p y x) :
    -p (∑ i, n i • s i) (∑ i, m i • s i) =
      (∑ i, (n i*m i) • W i)-
      (∑ i, ∑ j, if i < j then (n i*m j+n j*m i) • Delta i j else 0) := by
  classical
  rw [finite_pairing_expansion, double_sum_triangle]
  have hd : (∑ i, (n i*m i) • p (s i) (s i)) = -∑ i, (n i*m i) • W i := by
    simp only [hdiag, smul_neg, Finset.sum_neg_distrib]
  have hc : (∑ i, ∑ j, if i < j then
      (n i*m j) • p (s i) (s j)+(n j*m i) • p (s j) (s i) else 0) =
      ∑ i, ∑ j, if i < j then (n i*m j+n j*m i) • Delta i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [h, ite_true, hsym (s j) (s i), hmixed i j h]
      module
    · simp [h]
  rw [hd, hc]
  abel

theorem zero_degree_theta_polarization (p : Pairing (V := V) (B := B))
    (deg : V →ₗ[ℚ] ℚ) (theta : V → B)
    (hsym : ∀ x y, p x y = p y x)
    (hPD : ∀ D, deg D = 0 → theta D = -p D D)
    (x y : V) (hx : deg x = 0) (hy : deg y = 0) :
    theta (x+y)-theta x-theta y = (2:ℚ) • (-p x y) := by
  have hxy : deg (x+y) = 0 := by rw [map_add, hx, hy, add_zero]
  rw [hPD _ hxy, hPD _ hx, hPD _ hy]
  exact square_polarization p hsym x y

/-- The zero-sum constraint is preserved by addition of divisor coefficients. -/
theorem zero_sum_add {I : Type*} [Fintype I] (n m : I → ℚ)
    (hn : ∑ i, n i = 0) (hm : ∑ i, m i = 0) :
    ∑ i, (n i+m i) = 0 := by rw [Finset.sum_add_distrib, hn, hm]; simp

end ArithCoh.Parshin.AbelJacobiYuanDGH
