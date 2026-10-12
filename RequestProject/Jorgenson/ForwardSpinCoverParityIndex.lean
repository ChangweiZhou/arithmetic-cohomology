module

public import RequestProject.Jorgenson.ForwardSpinIntegerParitySummation
public import RequestProject.Jorgenson.ForwardSpinEllipticIndexTwoCovers
public import Mathlib.Tactic.Omega
public import Mathlib.Tactic.Ring

/-!
# THREE genuine index-two elliptic cover index equivalences

Not merely the earlier mode-by-mode x/y/diagonal eigenvalue identities:
we construct actual bijections between the whole Fourier lattice Z²
of each 2:1 elliptic covering and the DISJOINT UNION of the
untwisted base-frequency lattice with the appropriate nontrivial
half-spin frequency lattice.

Each map is globally bijective, including negative frequencies.
The diagonal one uses the crucial index transport
   (2m,m+n), (2m+1,m+n+1),
without dropping the n-m shift in the inverse.

This finishes the integer combinatorics needed for actual
cover heat/zeta direct sums. Summability and the series identities
are proved separately from the actual elliptic Gaussian estimates.

No new branch, Lean/Lake compilation or CI. Source-level candidate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Cover (2,tau), with Fourier coordinates (r/2,n). -/
def xSpinCoverParityEquiv :
    Sum (ℤ × ℤ) (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun s := match s with
    | .inl p => (2*p.1, p.2)
    | .inr p => (2*p.1+1, p.2)
  invFun p := if p.1 % 2 = 0
    then .inl (p.1 / 2,p.2)
    else .inr (p.1 / 2,p.2)
  left_inv := by
    rintro (⟨m,n⟩ | ⟨m,n⟩)
    · change (if (2*m)%2=0 then
          Sum.inl ((2*m)/2,n) else Sum.inr ((2*m)/2,n)) =
        Sum.inl (m,n)
      have hmod : (2*m)%2=0 := by omega
      have hdiv : (2*m)/2=m := by omega
      simp [hmod,hdiv]
    · change (if (2*m+1)%2=0 then
          Sum.inl ((2*m+1)/2,n) else Sum.inr ((2*m+1)/2,n)) =
        Sum.inr (m,n)
      have hmod : (2*m+1)%2≠0 := by omega
      have hdiv : (2*m+1)/2=m := by omega
      simp [hmod,hdiv]
  right_inv := by
    rintro ⟨r,n⟩
    by_cases h : r%2=0
    · change (if r%2=0 then
        (2*(r/2),n) else (2*(r/2)+1,n)) = (r,n)
      simp only [h,if_true]
      congr 1
      omega
    · change (if r%2=0 then
        (2*(r/2),n) else (2*(r/2)+1,n)) = (r,n)
      simp only [h,if_false]
      congr 1
      omega

/-- Cover (1,2*tau), with frequencies (m,r/2). -/
def ySpinCoverParityEquiv :
    Sum (ℤ × ℤ) (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun s := match s with
    | .inl p => (p.1,2*p.2)
    | .inr p => (p.1,2*p.2+1)
  invFun p := if p.2%2=0
    then .inl (p.1,p.2/2)
    else .inr (p.1,p.2/2)
  left_inv := by
    rintro (⟨m,n⟩ | ⟨m,n⟩)
    · change (if (2*n)%2=0 then
        Sum.inl (m,(2*n)/2) else Sum.inr (m,(2*n)/2)) =
        Sum.inl (m,n)
      have hmod : (2*n)%2=0 := by omega
      have hdiv : (2*n)/2=n := by omega
      simp [hmod,hdiv]
    · change (if (2*n+1)%2=0 then
        Sum.inl (m,(2*n+1)/2) else Sum.inr (m,(2*n+1)/2)) =
        Sum.inr (m,n)
      have hmod : (2*n+1)%2≠0 := by omega
      have hdiv : (2*n+1)/2=n := by omega
      simp [hmod,hdiv]
  right_inv := by
    rintro ⟨m,r⟩
    by_cases h : r%2=0
    · change (if r%2=0 then
        (m,2*(r/2)) else (m,2*(r/2)+1)) = (m,r)
      simp only [h,if_true]
      congr 1
      omega
    · change (if r%2=0 then
        (m,2*(r/2)) else (m,2*(r/2)+1)) = (m,r)
      simp only [h,if_false]
      congr 1
      omega

/-- Cover (2,1+tau); even (r,n)=(2m,m+n_base),
odd (r,n)=(2m+1,m+n_spin+1).
This is the *correct* integral shearing of the diagonal cover. -/
def diagonalSpinCoverParityEquiv :
    Sum (ℤ × ℤ) (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun s := match s with
    | .inl p => (2*p.1,p.1+p.2)
    | .inr p => (2*p.1+1,p.1+p.2+1)
  invFun p := if p.1%2=0
    then .inl (p.1/2,p.2-p.1/2)
    else .inr (p.1/2,p.2-p.1/2-1)
  left_inv := by
    rintro (⟨m,n⟩ | ⟨m,n⟩)
    · change (if (2*m)%2=0 then
        Sum.inl ((2*m)/2,(m+n)-(2*m)/2)
        else Sum.inr ((2*m)/2,(m+n)-(2*m)/2-1)) =
        Sum.inl (m,n)
      have hmod : (2*m)%2=0 := by omega
      have hdiv : (2*m)/2=m := by omega
      simp [hmod,hdiv]
    · change (if (2*m+1)%2=0 then
        Sum.inl ((2*m+1)/2,(m+n+1)-(2*m+1)/2)
        else Sum.inr ((2*m+1)/2,(m+n+1)-(2*m+1)/2-1)) =
        Sum.inr (m,n)
      have hmod : (2*m+1)%2≠0 := by omega
      have hdiv : (2*m+1)/2=m := by omega
      simp [hmod,hdiv]
  right_inv := by
    rintro ⟨r,v⟩
    by_cases h : r%2=0
    · change (if r%2=0 then
        (2*(r/2),r/2+(v-r/2)) else
        (2*(r/2)+1,r/2+(v-r/2-1)+1)) = (r,v)
      simp only [h,if_true]
      apply Prod.ext <;> omega
    · change (if r%2=0 then
        (2*(r/2),r/2+(v-r/2)) else
        (2*(r/2)+1,r/2+(v-r/2-1)+1)) = (r,v)
      simp only [h,if_false]
      apply Prod.ext <;> omega

/-- All THREE correct modes agree on the entire EVEN cover
sublattice, not just on a randomly chosen set of frequencies. -/
theorem spinCoverEvenModes_match_original (a b : ℝ) (m n : ℤ) :
    xSpinCoverEigenvalue a b (xSpinCoverParityEquiv (.inl (m,n))).1
      (xSpinCoverParityEquiv (.inl (m,n))).2 =
      spinHalfEigenvalue a b false false m n ∧
    ySpinCoverEigenvalue a b (ySpinCoverParityEquiv (.inl (m,n))).1
      (ySpinCoverParityEquiv (.inl (m,n))).2 =
      spinHalfEigenvalue a b false false m n ∧
    diagonalSpinCoverEigenvalue a b
      (diagonalSpinCoverParityEquiv (.inl (m,n))).1
      (diagonalSpinCoverParityEquiv (.inl (m,n))).2 =
      spinHalfEigenvalue a b false false m n := by
  simp only [xSpinCoverParityEquiv,ySpinCoverParityEquiv,
    Equiv.coe_fn_mk,Equiv.apply_symm_apply]
  exact ⟨xSpinCover_even a b m n,ySpinCover_even a b m n,
    diagonalSpinCover_even a b m n⟩

theorem spinCoverOddModes_match_original (a b : ℝ) (m n : ℤ) :
    xSpinCoverEigenvalue a b (xSpinCoverParityEquiv (.inr (m,n))).1
      (xSpinCoverParityEquiv (.inr (m,n))).2 =
      spinHalfEigenvalue a b true false m n ∧
    ySpinCoverEigenvalue a b (ySpinCoverParityEquiv (.inr (m,n))).1
      (ySpinCoverParityEquiv (.inr (m,n))).2 =
      spinHalfEigenvalue a b false true m n ∧
    diagonalSpinCoverEigenvalue a b
      (diagonalSpinCoverParityEquiv (.inr (m,n))).1
      (diagonalSpinCoverParityEquiv (.inr (m,n))).2 =
      spinHalfEigenvalue a b true true m n := by
  simp only [xSpinCoverParityEquiv,ySpinCoverParityEquiv,
    diagonalSpinCoverParityEquiv,Equiv.coe_fn_mk]
  exact ⟨xSpinCover_odd a b m n,ySpinCover_odd a b m n,
    diagonalSpinCover_odd a b m n⟩

end ArithCoh.Jorgenson.ForwardFlatTorus
