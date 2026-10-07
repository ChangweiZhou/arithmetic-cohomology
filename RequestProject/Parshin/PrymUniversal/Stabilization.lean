module
public import RequestProject.Parshin.PrymUniversal.Compression
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymUniversal
variable {R : Type*} [CommRing R] {r m : ℕ}

/-- The odd monomial identity block, with both indices reindexed to Fin. -/
def stabilized (A : Matrix (Fin r) (Fin m) R) (k : ℕ) :
    Matrix (Fin (r+k)) (Fin (m+k)) R :=
  (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Every even minor is an actual full minor after adjoining the odd
identity columns. This is sufficient for the full-packet upper bound. -/
theorem minorIdeal_le_stabilized (A : Matrix (Fin r) (Fin m) R) (k : ℕ) :
    Envelope.minorIdeal A ≤ Envelope.minorIdeal (stabilized A k) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨s,rfl⟩
  let u : Fin (r+k) → Fin (m+k) :=
    finSumFinEquiv ∘ Sum.map s id ∘ finSumFinEquiv.symm
  have he : ((stabilized A k).submatrix id u).submatrix finSumFinEquiv finSumFinEquiv=
      Matrix.fromBlocks (A.submatrix id s) 0 0 (1 : Matrix (Fin k) (Fin k) R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [stabilized,u,Matrix.submatrix_apply,Matrix.fromBlocks]
  have hd := Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin r ⊕ Fin k ≃ Fin (r+k))
    ((stabilized A k).submatrix id u)
  rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one] at hd
  change (A.submatrix id s).det∈Envelope.minorIdeal (stabilized A k)
  rw [hd]
  exact Ideal.subset_span (Set.mem_range.mpr ⟨u,rfl⟩)

theorem stabilized_order_le [IsDomain R] [IsDiscreteValuationRing R]
    (A : Matrix (Fin r) (Fin m) R) (k : ℕ) :
    PrymMixed.idealOrder (Envelope.minorIdeal (stabilized A k)) ≤
      PrymMixed.idealOrder (Envelope.minorIdeal A) := by
  apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
  apply (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp
  exact minorIdeal_le_stabilized A k (Submodule.IsPrincipal.generator_mem (Envelope.minorIdeal A))

theorem full_raw_bound [IsDomain R] [IsDiscreteValuationRing R] {N : ℕ}
    (a : Fin N → R) (n k : ℕ) (hN : 3≤N) :
    (N : ℕ∞)*(N-1 : ℕ)*PrymMixed.idealOrder
      (Envelope.minorIdeal (stabilized (fullEvenFinMatrix a n) k)) ≤
      3*IsDiscreteValuationRing.addVal R (branchDiscriminant a) := by
  exact (mul_le_mul_left' (stabilized_order_le (fullEvenFinMatrix a n) k) _).trans
    (full_even_raw_bound a n hN)

theorem genus_full_raw_bound [IsDomain R] [IsDiscreteValuationRing R]
    (g : ℕ) (hg : 3≤g) (a : Fin (2*g+2) → R) :
    ((2*g+2 : ℕ) : ℕ∞)*(2*g+1 : ℕ)*PrymMixed.idealOrder
      (Envelope.minorIdeal (stabilized (fullEvenFinMatrix a (2*g-4)) (g-2))) ≤
      3*IsDiscreteValuationRing.addVal R (branchDiscriminant a) := by
  simpa [show 2*g+2-1=2*g+1 by omega] using full_raw_bound a (2*g-4) (g-2) (by omega)
end ArithCoh.Parshin.PrymUniversal
