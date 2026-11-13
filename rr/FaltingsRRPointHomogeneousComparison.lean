import RequestProject.SerreLambda.RegularSequenceExactness
import RequestProject.SerreLambda.RegularSequenceExt
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! UNCOMPILED SOURCE CONSTRUCTION. This is the point-specific algebraic
body of the actual S3B-to-point comparison, not a residue theorem and not a
new Ext library. The original source-matrix and original augmentation
readbacks are listed explicitly at the end; this file does not assume a
residue normalization or claim those geometric readbacks are completed.

The homogeneous projection is over Int, so negative degrees mean ZERO.
The stage construction uses existing equation exactness, not projectivity
of projective-space twist sheaves. Its lift choices never inspect a trace.
-/
noncomputable section
open scoped Classical BigOperators
open ArithCoh.SerreLambda ArithCoh.RelativeCanonical MvPolynomial
namespace ArithCoh.Faltings.RRPointComparison

private abbrev S (N : ℕ) := MvPolynomial (Fin (N+1)) ℂ

private def monomialDegree {N : ℕ} (m : Fin (N+1) →₀ ℕ) : ℤ :=
  ∑ v, (m v : ℤ)

private theorem monomialDegree_add {N : ℕ} (m n : Fin (N+1) →₀ ℕ) :
    monomialDegree (m+n) = monomialDegree m + monomialDegree n := by
  simp [monomialDegree, Finset.sum_add_distrib]

/-- Literal coefficient filter, including negative degrees. -/
private def coeffProjection {N : ℕ} (d : ℤ) (p : S N) : S N :=
  Finsupp.filter (fun m => monomialDegree m = d) p

private theorem coeff_coeffProjection {N : ℕ} (d : ℤ) (p : S N)
    (m : Fin (N+1) →₀ ℕ) :
    MvPolynomial.coeff m (coeffProjection d p) =
      if monomialDegree m = d then MvPolynomial.coeff m p else 0 := rfl

private theorem coeffProjection_add {N : ℕ} (d : ℤ) (p q : S N) :
    coeffProjection d (p+q) = coeffProjection d p + coeffProjection d q := by
  ext m
  simp only [coeff_coeffProjection, MvPolynomial.coeff_add]
  split_ifs <;> simp

private theorem coeffProjection_neg {N : ℕ} (d : ℤ) (p : S N) :
    coeffProjection d (-p) = -coeffProjection d p := by
  ext m
  simp only [coeff_coeffProjection, MvPolynomial.coeff_neg]
  split_ifs <;> simp

private theorem coeffProjection_zero {N : ℕ} (d : ℤ) :
    coeffProjection d (0 : S N) = 0 := by
  ext m
  simp only [coeff_coeffProjection, MvPolynomial.coeff_zero, ite_self]

private theorem coeffProjection_idem {N : ℕ} (d : ℤ) (p : S N) :
    coeffProjection d (coeffProjection d p) = coeffProjection d p := by
  ext m
  simp only [coeff_coeffProjection]
  split_ifs <;> rfl

private theorem coeffProjection_negative {N : ℕ} (d : ℤ) (hd : d < 0)
    (p : S N) : coeffProjection d p = 0 := by
  ext m
  have hm : 0 ≤ monomialDegree m := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [coeff_coeffProjection, if_neg (by omega), MvPolynomial.coeff_zero]

/-- A homogeneous factor moves the projection degree by its ACTUAL degree.
This coefficient proof is also valid when d-r is negative. -/
private theorem coeffProjection_mul {N : ℕ} (d r : ℤ) (p q : S N)
    (hq : coeffProjection r q = q) :
    coeffProjection d (p*q) = coeffProjection (d-r) p * q := by
  ext m
  rw [coeff_coeffProjection, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have key : ∀ uv ∈ Finset.antidiagonal m, MvPolynomial.coeff uv.2 q ≠ 0 →
      monomialDegree uv.2 = r ∧ monomialDegree uv.1 + monomialDegree uv.2 = monomialDegree m := by
    intro uv huv hz
    have huv' : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
    have hq' := congrArg (MvPolynomial.coeff uv.2) hq
    rw [coeff_coeffProjection] at hq'
    refine ⟨?_, by rw [← monomialDegree_add, huv']⟩
    by_contra hn
    rw [if_neg hn] at hq'
    exact hz hq'.symm
  by_cases hm : monomialDegree m = d
  · rw [if_pos hm]
    apply Finset.sum_congr rfl
    intro uv huv
    by_cases hz : MvPolynomial.coeff uv.2 q = 0
    · simp [hz]
    · obtain ⟨hr, hdeg⟩ := key uv huv hz
      rw [coeff_coeffProjection, if_pos (by omega)]
  · rw [if_neg hm]
    symm
    apply Finset.sum_eq_zero
    intro uv huv
    by_cases hz : MvPolynomial.coeff uv.2 q = 0
    · simp [hz]
    · obtain ⟨hr, hdeg⟩ := key uv huv hz
      rw [coeff_coeffProjection, if_neg (by omega), zero_mul]

/-- Coefficientwise projection on the existing recursive equation terms. -/
private def termProjection (N : ℕ) (d : ℤ) :
    (n q : ℕ) → EquationTerm (S N) n q → EquationTerm (S N) n q
  | 0, 0, x => coeffProjection d x
  | 0, _+1, _ => 0
  | n+1, 0, x => termProjection N d n 0 x
  | n+1, q+1, x =>
      (termProjection N d n (q+1) x.1, termProjection N d n q x.2)

private theorem termProjection_zero (N : ℕ) (d : ℤ) : ∀ n q,
    termProjection N d n q 0 = 0 := by
  intro n
  induction n with
  | zero => intro q; cases q <;> simp [termProjection, coeffProjection_zero]
  | succ n ih =>
    intro q
    cases q <;> simp [termProjection, ih, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero]

private theorem termProjection_add (N : ℕ) (d : ℤ) : ∀ n q
    (x y : EquationTerm (S N) n q),
    termProjection N d n q (x+y) =
      termProjection N d n q x + termProjection N d n q y := by
  intro n
  induction n with
  | zero =>
    intro q x y
    cases q
    · exact coeffProjection_add d x y
    · exact @Subsingleton.elim _ (equationTerm_subsingleton (S N) 0 _ (Nat.succ_pos _)) _ _
  | succ n ih =>
    intro q
    cases q with
    | zero => intro x y; exact ih 0 x y
    | succ q => intro x y; exact Prod.ext (ih (q+1) x.1 y.1) (ih q x.2 y.2)

private theorem termProjection_neg (N : ℕ) (d : ℤ) : ∀ n q
    (x : EquationTerm (S N) n q),
    termProjection N d n q (-x) = -termProjection N d n q x := by
  intro n
  induction n with
  | zero =>
    intro q x
    cases q
    · exact coeffProjection_neg d x
    · exact @Subsingleton.elim _ (equationTerm_subsingleton (S N) 0 _ (Nat.succ_pos _)) _ _
  | succ n ih =>
    intro q
    cases q with
    | zero => intro x; exact ih 0 x
    | succ q => intro x; exact Prod.ext (ih (q+1) x.1) (ih q x.2)

private theorem termProjection_smul (N : ℕ) (d r : ℤ) (b : S N)
    (hb : coeffProjection r b = b) : ∀ n q (x : EquationTerm (S N) n q),
    termProjection N d n q (b • x) = b • termProjection N (d-r) n q x := by
  intro n
  induction n with
  | zero =>
    intro q x
    cases q
    · simpa only [termProjection, smul_eq_mul, mul_comm] using
        coeffProjection_mul d r x b hb
    · exact @Subsingleton.elim _ (equationTerm_subsingleton (S N) 0 _ (Nat.succ_pos _)) _ _
  | succ n ih =>
    intro q
    cases q with
    | zero => intro x; exact ih 0 x
    | succ q => intro x; exact Prod.ext (ih (q+1) x.1) (ih q x.2)

private theorem termProjection_idem (N : ℕ) (d : ℤ) : ∀ n q
    (x : EquationTerm (S N) n q),
    termProjection N d n q (termProjection N d n q x) =
      termProjection N d n q x := by
  intro n
  induction n with
  | zero =>
    intro q x
    cases q
    · exact coeffProjection_idem d x
    · exact @Subsingleton.elim _ (equationTerm_subsingleton (S N) 0 _ (Nat.succ_pos _)) _ _
  | succ n ih =>
    intro q
    cases q with
    | zero => intro x; exact ih 0 x
    | succ q => intro x; exact Prod.ext (ih (q+1) x.1) (ih q x.2)

/-- The exact homogeneous-degree identity for the ORIGINAL differential. -/
private theorem termProjection_differential (N : ℕ) (d : ℤ) :
    ∀ n (f : Fin n → S N) (hf : ∀ r, coeffProjection 1 (f r) = f r)
      q (x : EquationTerm (S N) n (q+1)),
      termProjection N (d+1) n q (equationDifferential f q x) =
        equationDifferential f q (termProjection N d n (q+1) x) := by
  intro n
  induction n with
  | zero => intros; simp [equationDifferential, termProjection_zero]
  | succ n ih =>
    intro f hf q x
    rcases x with ⟨x,y⟩
    cases q with
    | zero =>
      simp only [equationDifferential_succ_zero, termProjection,
        termProjection_add, termProjection_smul N (d+1) 1 _ (hf (Fin.last n)),
        show d+1-1=d by ring]
      rw [ih (fun r => f r.castSucc) (fun r => hf r.castSucc) 0 x]
    | succ q =>
      apply Prod.ext
      · simp only [equationDifferential_succ_succ, termProjection,
          termProjection_add, termProjection_smul N (d+1) 1 _ (hf (Fin.last n)),
          show d+1-1=d by ring]
        rw [ih (fun r => f r.castSucc) (fun r => hf r.castSucc) (q+1) x]
      · simp only [equationDifferential_succ_succ, termProjection, termProjection_neg]
        rw [ih (fun r => f r.castSucc) (fun r => hf r.castSucc) q y]

/-- A single existing exactness lift, followed by the required homogeneous
projection. This is not a degree-bounded lifting assumption. -/
private theorem pointHomogeneousPreimage (N : ℕ) (f : Fin N → S N)
    (hf : RegularEquationFamily N f)
    (hfdeg : ∀ r, coeffProjection 1 (f r) = f r)
    (q : ℕ) (d : ℤ) (z : EquationTerm (S N) N (q+1))
    (hz : equationDifferential f q z = 0)
    (hdeg : termProjection N (d+1) N (q+1) z = z) :
    ∃ w : EquationTerm (S N) N (q+2),
      equationDifferential f (q+1) w = z ∧
      termProjection N d N (q+2) w = w := by
  obtain ⟨w,hw⟩ := equationDifferential_exact f hf q z hz
  refine ⟨termProjection N d N (q+2) w, ?_, termProjection_idem N d N (q+2) w⟩
  rw [← termProjection_differential N d N f hfdeg (q+1) w, hw, hdeg]

/-- The degree-zero step uses the SAME quotient augmentation. -/
private theorem pointHomogeneousAugmentationPreimage (N : ℕ) (f : Fin N → S N)
    (hfdeg : ∀ r, coeffProjection 1 (f r) = f r)
    (d : ℤ) (z : EquationTerm (S N) N 0)
    (hz : equationAugmentation f z = 0)
    (hdeg : termProjection N (d+1) N 0 z = z) :
    ∃ w : EquationTerm (S N) N 1,
      equationDifferential f 0 w = z ∧
      termProjection N d N 1 w = w := by
  obtain ⟨w,hw⟩ := (equationAugmentation_exact f z).mp hz
  refine ⟨termProjection N d N 1 w, ?_, termProjection_idem N d N 1 w⟩
  rw [← termProjection_differential N d N f hfdeg 0 w, hw, hdeg]


private theorem termProjection_sum (N : ℕ) (d : ℤ) (n q : ℕ)
    {I : Type} (s : Finset I) (x : I → EquationTerm (S N) n q) :
    termProjection N d n q (∑ i ∈ s, x i) =
      ∑ i ∈ s, termProjection N d n q (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [termProjection_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, termProjection_add, ih]


/-- The indexed equations use the ACTUAL containing coordinate i. -/
private def pointEquations (N : ℕ) (i : Fin (N+1)) (a : Fin N → ℂ)
    (r : Fin N) : S N := X (i.succAbove r) - C (a r) * X i

private theorem coeffProjection_C (N : ℕ) (c : ℂ) :
    coeffProjection 0 (C c : S N) = C c := by
  change Finsupp.filter _ (Finsupp.single 0 c) = Finsupp.single 0 c
  exact Finsupp.filter_single_of_pos (p := fun m => monomialDegree m = 0)
    (by simp [monomialDegree])

private theorem coeffProjection_X (N : ℕ) (i : Fin (N+1)) :
    coeffProjection 1 (X i : S N) = X i := by
  change Finsupp.filter _ (Finsupp.single (Finsupp.single i 1) 1) = _
  exact Finsupp.filter_single_of_pos (p := fun m => monomialDegree m = 1)
    (by simp [monomialDegree, Finsupp.single_apply])

private theorem coeffProjection_X_pow (N : ℕ) (i : Fin (N+1)) (d : ℕ) :
    coeffProjection (d : ℤ) ((X i : S N)^d) = (X i)^d := by
  induction d with
  | zero => simpa using coeffProjection_C N 1
  | succ d ih =>
    rw [pow_succ, coeffProjection_mul _ 1 _ _ (coeffProjection_X N i)]
    have hd : ((d+1 : ℕ) : ℤ)-1 = d := by omega
    rw [hd, ih]

private theorem pointEquations_degree (N : ℕ) (i : Fin (N+1)) (a : Fin N → ℂ)
    (r : Fin N) : coeffProjection 1 (pointEquations N i a r) = pointEquations N i a r := by
  unfold pointEquations
  rw [sub_eq_add_neg, coeffProjection_add, coeffProjection_neg,
    coeffProjection_X, coeffProjection_mul 1 1 _ _ (coeffProjection_X N i)]
  norm_num only [sub_self]
  rw [coeffProjection_C]

/-- Actual polynomial representing the original augmentation coefficient.
alpha is to be DEFINED by the original point evaluation, not normalized. -/
private def pointZeroColumn (N : ℕ) (i : Fin (N+1)) (d : ℕ) (alpha : ℂ) :
    EquationTerm (S N) N 0 :=
  (equationZeroEquiv (S N) N).symm (C alpha * X i ^ d)

private theorem termProjection_zeroEquiv (N : ℕ) (d : ℤ) : ∀ n
    (z : EquationTerm (S N) n 0),
    equationZeroEquiv (S N) n (termProjection N d n 0 z) =
      coeffProjection d (equationZeroEquiv (S N) n z) := by
  intro n
  induction n with
  | zero => intro z; rfl
  | succ n ih => exact ih

private theorem pointZeroColumn_degree (N : ℕ) (i : Fin (N+1)) (d : ℕ) (alpha : ℂ) :
    termProjection N (d : ℤ) N 0 (pointZeroColumn N i d alpha) =
      pointZeroColumn N i d alpha := by
  apply (equationZeroEquiv (S N) N).injective
  rw [termProjection_zeroEquiv]
  simp only [pointZeroColumn, LinearEquiv.apply_symm_apply]
  rw [coeffProjection_mul (d : ℤ) (d : ℤ) _ _ (coeffProjection_X_pow N i d),
    sub_self, coeffProjection_C]


/-- Coordinate indexing of the ORIGINAL recursive equation complex. -/
private def PointIndex : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _+1 => PEmpty
  | n+1, 0 => PointIndex n 0
  | n+1, q+1 => PointIndex n (q+1) ⊕ PointIndex n q

private instance pointIndexFintype : ∀ n q, Fintype (PointIndex n q)
  | 0, 0 => inferInstanceAs (Fintype PUnit)
  | 0, _+1 => inferInstanceAs (Fintype PEmpty)
  | n+1, 0 => pointIndexFintype n 0
  | n+1, q+1 => by
      letI := pointIndexFintype n (q+1)
      letI := pointIndexFintype n q
      exact inferInstanceAs (Fintype (PointIndex n (q+1) ⊕ PointIndex n q))

private def pointCoordinates (N : ℕ) : ∀ n q,
    EquationTerm (S N) n q →ₗ[S N] (PointIndex n q → S N)
  | 0, 0 => LinearMap.pi (fun _ => LinearMap.id)
  | 0, _+1 => LinearMap.pi (fun i => PEmpty.elim i)
  | n+1, 0 => pointCoordinates N n 0
  | n+1, q+1 =>
      LinearMap.pi (fun i => Sum.elim
        (fun r => (LinearMap.proj r).comp ((pointCoordinates N n (q+1)).comp
          (LinearMap.fst (S N) (EquationTerm (S N) n (q+1)) (EquationTerm (S N) n q))))
        (fun r => (LinearMap.proj r).comp ((pointCoordinates N n q).comp
          (LinearMap.snd (S N) (EquationTerm (S N) n (q+1)) (EquationTerm (S N) n q)))) i)

private def pointBasis (N : ℕ) : ∀ n q,
    PointIndex n q → EquationTerm (S N) n q
  | 0, 0, _ => (1 : S N)
  | 0, _+1, i => PEmpty.elim i
  | n+1, 0, i => pointBasis N n 0 i
  | n+1, q+1, Sum.inl i => (pointBasis N n (q+1) i, 0)
  | n+1, q+1, Sum.inr i => (0, pointBasis N n q i)

private theorem eqTerm_add_mk {N n q : ℕ} (a b : EquationTerm (S N) n (q+1))
    (c d : EquationTerm (S N) n q) :
    ((a, c) : EquationTerm (S N) (n+1) (q+1)) + (b, d) = (a + b, c + d) := rfl

private theorem eqTerm_smul_mk {N n q : ℕ} (r : S N) (a : EquationTerm (S N) n (q+1))
    (c : EquationTerm (S N) n q) :
    r • ((a, c) : EquationTerm (S N) (n+1) (q+1)) = (r • a, r • c) := rfl

private theorem eqTerm_sum {N n q : ℕ} {ι : Type} (s : Finset ι)
    (g : ι → EquationTerm (S N) (n+1) (q+1)) :
    (∑ i ∈ s, g i) =
      ((∑ i ∈ s, (g i).1, ∑ i ∈ s, (g i).2) : EquationTerm (S N) (n+1) (q+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Finset.sum_insert ha]
    rfl

private theorem pointCoordinates_reconstruct (N : ℕ) : ∀ n q
    (z : EquationTerm (S N) n q),
    (∑ i : PointIndex n q, pointCoordinates N n q z i • pointBasis N n q i) = z := by
  intro n
  induction n with
  | zero =>
    intro q z
    cases q
    · simp [pointCoordinates, pointBasis, smul_eq_mul, PointIndex]
      rfl
    · exact @Subsingleton.elim _ (equationTerm_subsingleton (S N) 0 _ (Nat.succ_pos _)) _ _
  | succ n ih =>
    intro q z
    cases q with
    | zero => exact ih 0 z
    | succ q =>
      rcases z with ⟨x,y⟩
      erw [Fintype.sum_sum_type]
      rw [eqTerm_sum, eqTerm_sum, eqTerm_add_mk]
      apply Prod.ext
      · calc _ = (∑ i, pointCoordinates N n (q+1) x i • pointBasis N n (q+1) i) +
              ∑ i : PointIndex n q, (0 : EquationTerm (S N) n (q+1)) :=
            congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => rfl)
              (Finset.sum_congr rfl fun i _ => smul_zero _)
          _ = x := by rw [Finset.sum_const_zero, add_zero]; exact ih (q+1) x
      · calc _ = (∑ i : PointIndex n (q+1), (0 : EquationTerm (S N) n q)) +
              ∑ i, pointCoordinates N n q y i • pointBasis N n q i :=
            congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => smul_zero _)
              (Finset.sum_congr rfl fun i _ => rfl)
          _ = y := by rw [Finset.sum_const_zero, zero_add]; exact ih q y

private theorem pointCoordinates_projection (N : ℕ) (d : ℤ) : ∀ n q
    (z : EquationTerm (S N) n q) (i : PointIndex n q),
    pointCoordinates N n q (termProjection N d n q z) i =
      coeffProjection d (pointCoordinates N n q z i) := by
  intro n
  induction n with
  | zero =>
    intro q z i
    cases q
    · rfl
    · exact PEmpty.elim i
  | succ n ih =>
    intro q z i
    cases q with
    | zero => exact ih 0 z i
    | succ q =>
      cases i with
      | inl i => exact ih (q+1) z.1 i
      | inr i => exact ih q z.2 i

/-- Differential matrix on the original recursive coordinate basis. -/
private def pointDifferentialMatrix (N : ℕ) (f : Fin N → S N) (k : ℕ)
    (b : PointIndex N k) (a : PointIndex N (k+1)) : S N :=
  pointCoordinates N N k (equationDifferential f k (pointBasis N N (k+1) a)) b

private theorem pointDifferentialMatrix_apply (N : ℕ) (f : Fin N → S N) (k : ℕ)
    (z : EquationTerm (S N) N (k+1)) (b : PointIndex N k) :
    pointCoordinates N N k (equationDifferential f k z) b =
      ∑ a, pointDifferentialMatrix N f k b a * pointCoordinates N N (k+1) z a := by
  conv_lhs => rw [← pointCoordinates_reconstruct N N (k+1) z]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

section ActualMatrixInduction
/- These parameters are the original matrix/degree readbacks named below,
not additional geometric inputs. The construction is private to this one
point application and has no residue normalization field. -/
variable (N : ℕ) (f : Fin N → S N)
  (hf : RegularEquationFamily N f)
  (hfdeg : ∀ r, coeffProjection 1 (f r) = f r)
  (rank degree : ℕ → ℕ)
  (D : ∀ k, Fin (rank k) → Fin (rank (k+1)) → S N)
  (Dsq : ∀ k (b : Fin (rank k)) (a : Fin (rank (k+2))),
    ∑ t, D k b t * D (k+1) t a = 0)
  (Ddeg : ∀ k b a,
    coeffProjection ((degree (k+1) : ℤ)-degree k) (D k b a) = D k b a)

private structure PointLiftStage (n : ℕ) where
  previous : Fin (rank n) → EquationTerm (S N) N n
  current : Fin (rank (n+1)) → EquationTerm (S N) N (n+1)
  previous_degree : ∀ b,
    termProjection N ((degree n : ℤ)-n) N n (previous b) = previous b
  current_degree : ∀ a,
    termProjection N ((degree (n+1) : ℤ)-(n+1)) N (n+1) (current a) = current a
  square : ∀ a, equationDifferential f n (current a) =
    ∑ b, D n b a • previous b

private def pointNextCycle {n : ℕ}
    (T : PointLiftStage N f rank degree D n) (a : Fin (rank (n+2))) :
    EquationTerm (S N) N (n+1) := ∑ b, D (n+1) b a • T.current b

include Dsq in
private theorem pointNextCycle_closed {n : ℕ}
    (T : PointLiftStage N f rank degree D n) (a : Fin (rank (n+2))) :
    equationDifferential f n (pointNextCycle N f rank degree D T a) = 0 := by
  simp only [pointNextCycle, map_sum, map_smul, T.square, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [smul_smul]
  calc
    (∑ b, ∑ t, (D (n+1) t a * D n b t) • T.previous b) =
        ∑ b, (∑ t, D n b t * D (n+1) t a) • T.previous b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_comm]
    _ = 0 := by simp only [Dsq, zero_smul, Finset.sum_const_zero]

include Ddeg in
private theorem pointNextCycle_degree {n : ℕ}
    (T : PointLiftStage N f rank degree D n) (a : Fin (rank (n+2))) :
    termProjection N (((degree (n+2) : ℤ)-(n+2))+1) N (n+1)
      (pointNextCycle N f rank degree D T a) = pointNextCycle N f rank degree D T a := by
  unfold pointNextCycle
  rw [termProjection_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [termProjection_smul N _ ((degree (n+2) : ℤ)-degree (n+1))
    (D (n+1) b a) (Ddeg (n+1) b a)]
  have hd : (((degree (n+2) : ℤ)-(n+2))+1) -
      ((degree (n+2) : ℤ)-degree (n+1)) = (degree (n+1) : ℤ)-(n+1) := by
    push_cast
    ring
  rw [hd, T.current_degree]

private def pointLiftStageNext {n : ℕ}
    (T : PointLiftStage N f rank degree D n) :
    PointLiftStage N f rank degree D (n+1) := by
  let lift (a : Fin (rank (n+2))) := pointHomogeneousPreimage N f hf hfdeg n
    ((degree (n+2) : ℤ)-(n+2)) (pointNextCycle N f rank degree D T a)
    (pointNextCycle_closed N f rank degree D Dsq T a)
    (pointNextCycle_degree N f rank degree D Ddeg T a)
  exact
    { previous := T.current
      current := fun a => Classical.choose (lift a)
      previous_degree := T.current_degree
      current_degree := fun a => (Classical.choose_spec (lift a)).2
      square := fun a => (Classical.choose_spec (lift a)).1 }

variable
  (kappa0 : Fin (rank 0) → EquationTerm (S N) N 0)
  (kappa0_degree : ∀ b,
    termProjection N (degree 0 : ℤ) N 0 (kappa0 b) = kappa0 b)
  (kappa0_augmentation : ∀ a : Fin (rank 1),
    equationAugmentation f (∑ b, D 0 b a • kappa0 b) = 0)

include Ddeg kappa0_degree in
private theorem pointFirstCycle_degree (a : Fin (rank 1)) :
    termProjection N (((degree 1 : ℤ)-1)+1) N 0
      (∑ b, D 0 b a • kappa0 b) = ∑ b, D 0 b a • kappa0 b := by
  rw [termProjection_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [termProjection_smul N _ ((degree 1 : ℤ)-degree 0)
    (D 0 b a) (Ddeg 0 b a)]
  have hd : (((degree 1 : ℤ)-1)+1)-((degree 1 : ℤ)-degree 0) = degree 0 := by ring
  rw [hd, kappa0_degree]

private def pointLiftStageZero : PointLiftStage N f rank degree D 0 := by
  let lift (a : Fin (rank 1)) := pointHomogeneousAugmentationPreimage N f hfdeg
    ((degree 1 : ℤ)-1) (∑ b, D 0 b a • kappa0 b) (kappa0_augmentation a)
    (pointFirstCycle_degree N rank degree D Ddeg kappa0 kappa0_degree a)
  exact
    { previous := kappa0
      current := fun a => Classical.choose (lift a)
      previous_degree := by simpa using kappa0_degree
      current_degree := fun a => (Classical.choose_spec (lift a)).2
      square := fun a => (Classical.choose_spec (lift a)).1 }

private def pointLiftStages : (n : ℕ) → PointLiftStage N f rank degree D n
  | 0 => pointLiftStageZero N f hfdeg rank degree D Ddeg kappa0
      kappa0_degree kappa0_augmentation
  | n+1 => pointLiftStageNext N f hf hfdeg rank degree D Dsq Ddeg (pointLiftStages n)

/-- Actual recursive entries. No independent choices of incompatible
finite prefixes are made: every stage is the successor of the preceding. -/
private def pointKappaColumn : (n : ℕ) → Fin (rank n) → EquationTerm (S N) N n
  | 0 => kappa0
  | n+1 => (pointLiftStages N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n).current

private theorem pointKappaColumn_chain (n : ℕ) (a : Fin (rank (n+1))) :
    equationDifferential f n
      (pointKappaColumn N f hf hfdeg rank degree D Dsq Ddeg kappa0
        kappa0_degree kappa0_augmentation (n+1) a) =
    ∑ b, D n b a • pointKappaColumn N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n b := by
  cases n with
  | zero =>
    exact (pointLiftStages N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation 0).square a
  | succ n =>
    exact (pointLiftStages N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation (n+1)).square a

private theorem pointKappaColumn_degree (n : ℕ) (a : Fin (rank n)) :
    termProjection N ((degree n : ℤ)-n) N n
      (pointKappaColumn N f hf hfdeg rank degree D Dsq Ddeg kappa0
        kappa0_degree kappa0_augmentation n a) =
    pointKappaColumn N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n a := by
  cases n with
  | zero => simpa [pointKappaColumn] using kappa0_degree a
  | succ n =>
    exact (pointLiftStages N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n).current_degree a


private def pointKappaMatrix (n : ℕ) (b : PointIndex N n) (a : Fin (rank n)) : S N :=
  pointCoordinates N N n
    (pointKappaColumn N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n a) b

private theorem pointKappaMatrix_degree (n : ℕ) (b : PointIndex N n) (a : Fin (rank n)) :
    coeffProjection ((degree n : ℤ)-n)
      (pointKappaMatrix N f hf hfdeg rank degree D Dsq Ddeg kappa0
        kappa0_degree kappa0_augmentation n b a) =
    pointKappaMatrix N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n b a := by
  unfold pointKappaMatrix
  rw [← pointCoordinates_projection, pointKappaColumn_degree]

/-- This is the exact finite matrix square required by PolyDataHom.comm. -/
private theorem pointKappaMatrix_chain (n : ℕ) (b : PointIndex N n)
    (a : Fin (rank (n+1))) :
    (∑ t, pointKappaMatrix N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n b t * D n t a) =
    ∑ t, pointDifferentialMatrix N f n b t *
      pointKappaMatrix N f hf hfdeg rank degree D Dsq Ddeg kappa0
        kappa0_degree kappa0_augmentation (n+1) t a := by
  have h := congrArg (fun z => pointCoordinates N N n z b)
    (pointKappaColumn_chain N f hf hfdeg rank degree D Dsq Ddeg kappa0
      kappa0_degree kappa0_augmentation n a)
  dsimp only at h
  rw [pointDifferentialMatrix_apply] at h
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [pointKappaMatrix, mul_comm] using h.symm

end ActualMatrixInduction

end ArithCoh.Faltings.RRPointComparison

/- EXACT REMAINING SOURCE TERMS, NOT NEW HYPOTHESES OF AN RR THEOREM.

For the original scalar-extended curve-unit P_sigma, extract each nonnegative
Laurent polynomial matrix to D_k over S by coefficient reindexing. Put
  d_k := (resolutionPresentation (O_K) N GX k).degree : Nat.
The original P.mat_poly and s3bDeg_nat prove each D_k entry homogeneous of
degree d_(k+1)-d_k. P.mat_mul proves D_k D_(k+1)=0 by injectivity of the
polynomial-to-Laurent map. These are source-data readbacks, not exactness
assumptions on P_sigma as a polynomial module complex.

For the SAME original point, alpha_b is the original resolutionPi frame
at U_i, composed with the actual GX -> O_p quotient. Define
  kappa_0(e_b) := equationZeroEquiv.symm (C(alpha_b) * X_i^d_0).
The necessary original-arrow equation is
  sum_b alpha_b * D_0(b,a)(1,a_1,...,a_N) = 0.
Its proof is the original augmentation-zero square evaluated on the SAME
chart frame, using Lambda_twistSumMap, not a supplied kernel condition.
The global augmentation square additionally uses the original twist frame
transition (X_i/X_l)^d_0; off p the target stalk vanishes.

Define kappa_(k+1)(e_a) from the preimage theorem above applied to
  z := sum_b D_k(b,a) • kappa_k(e_b).
The homogeneous degree of z is d_(k+1)-k; the chosen preimage degree is
  d_(k+1)-(k+1), including its negative-zero branch.
Its cycle equation is obtained from the already constructed chain square
and P.mat_mul, by interchanging the two finite sums. Extend S-linearly on
the actual source basis; use the recursive EquationTerm coordinate basis
for the PolyDataHom matrix. All requested comm/poly equations then are
exactly the proved preimage/homogeneity equations, not additional premises.

This file contains the actual projection, homogeneous preimage, coherent
recursive columns, strict chain square, and homogeneous-degree proof bodies.
The native recursive-basis matrix and its exact polynomial comm/degree
equations are included. The original-alpha readback, actual regular-family
proof, and polynomial/Laurent reindexing to PolyDataHom are NOT YET WRITTEN
AS LEAN DECLARATIONS. No kappa theorem,
trace-one theorem, or numerical adjunction is claimed from this file.
-/
