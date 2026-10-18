import RequestProject.Parshin.PicardDirectDeligneSection.TensorCube
import RequestProject.Parshin.PicardDelignePetri.Arithmetic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDirectDeligneSection
variable {R : Type*} [CommRing R]

/-- Extended length-order, so no finiteness/DVR hypothesis is silently added. -/
theorem order_power (s : R) (hs : s∈nonZeroDivisors R) (n : ℕ) :
    Ring.ord R (s^n)=(n:ℕ∞)*Ring.ord R s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Ring.ord_mul R hs,ih]
    simp [Nat.cast_add,add_mul]

lemma order_unit_mul (u : Rˣ) (a : R) : Ring.ord R ((u:R)*a)=Ring.ord R a := by
  unfold Ring.ord
  rw [Ideal.span_singleton_mul_left_unit u.isUnit a]

/-- Applying the actual tensor map produces order nine, including unit
changes of either local determinant frame. -/
theorem direct_coefficient_order (v u : Rˣ) (s : R) (hs : s∈nonZeroDivisors R) :
    Ring.ord R ((v:R)^3*(u:R)*s^9)=9*Ring.ord R s := by
  have hI : Ideal.span {((v:R)^3*(u:R))*s^9}=Ideal.span {s^9} :=
    Ideal.span_singleton_mul_left_unit ((v.isUnit.pow 3).mul u.isUnit) (s^9)
  have h := congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) hI
  exact h.trans (order_power s hs 9)

theorem normalized_direct_degree {ι : Type*} (T : Finset ι) (n e f : ι → ℝ)
    (k degree logp : ℝ) (hdegree : degree≠0)
    (hn : ∀ v∈T,6*n v=e v*k) (hef : ∑ v∈T,e v*f v=degree) :
    (∑ v∈T,9*n v*f v)*logp/degree=9*(k*logp/6) := by
  have h := (PicardDelignePetri.normalized_local_degrees T n e f k degree logp hdegree hn hef).2
  have hsum : (∑ v∈T,9*n v*f v)=3*(∑ v∈T,3*n v*f v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hsum]
  calc
    _=3*((∑ v∈T,3*n v*f v)*logp/degree) := by ring
    _=9*(k*logp/6) := by rw [h];ring

/-- Direct rational-section degree identity, with any fixed convention
constant displayed. No Hodge height or Noether identity is needed. -/
theorem direct_defect (w d delta logPsi c : ℝ)
    (h : 3*w=9*d-logPsi+c) :
    w-3*(d+delta)=-(1/3)*logPsi-3*delta+c/3 := by linarith

end ArithCoh.Parshin.PicardDirectDeligneSection
