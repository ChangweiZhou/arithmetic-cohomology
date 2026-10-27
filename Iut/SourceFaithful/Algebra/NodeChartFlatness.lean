import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Flatness of the node chart `R[x,y]/(xy - q)` for an arbitrary nonzerodivisor `q`

Bounded kernel for the source-thickness follow-up (`GateA_NodalChain_Thickness.md`).
`q` is any nonzerodivisor (for a DVR: `q = u * π ^ e` with `e ≥ 1`); no uniformizer,
regularity or field hypothesis is used.

* `nodeToLaurent q : R[x,y] → R[T,T⁻¹]`, `x ↦ T`, `y ↦ q T⁻¹`.
* `nodeToLaurent_ker` : its kernel is exactly `(xy - q)`.
* `nodeChart_injective` : hence `A = R[x,y]/(xy-q)` embeds in `R[T,T⁻¹]`.
* `nodeChart_smul_eq_zero` : over a domain, `A` is `R`-torsion-free.
* `nodeChart_flat` : over a PID (e.g. a DVR), `A` is `R`-flat.
* `isUnit_of_map_isUnit_of_ker_le_jacobson` : units lift along surjections whose kernel
  lies in the Jacobson radical (used for the surjectivity of unit transition maps).
-/



namespace GateAKernels.NodeThickness

open MvPolynomial LaurentPolynomial

variable {R : Type*} [CommRing R] (q : R)

/-- The node ideal `(xy - q)` in `R[x,y]`, with `x = X 0`, `y = X 1`. -/
noncomputable abbrev nodeIdeal : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {X 0 * X 1 - MvPolynomial.C q}

/-- The node chart `A = R[x,y]/(xy - q)`. -/
abbrev NodeChart := MvPolynomial (Fin 2) R ⧸ nodeIdeal q

/-- `x ↦ T`, `y ↦ q T⁻¹`. -/
noncomputable def nodeToLaurent : MvPolynomial (Fin 2) R →ₐ[R] R[T;T⁻¹] :=
  MvPolynomial.aeval ![T 1, LaurentPolynomial.C q * T (-1)]

/-- Normal form `Σ fₙ xⁿ + Σ gₙ y^(n+1)`. -/
noncomputable def nf (f g : ℕ →₀ R) : MvPolynomial (Fin 2) R :=
  f.sum (fun n c => MvPolynomial.C c * X 0 ^ n) + g.sum (fun n c => MvPolynomial.C c * X 1 ^ (n + 1))

lemma nf_add (f f' g g' : ℕ →₀ R) : nf (f + f') (g + g') = nf f g + nf f' g' := by
  unfold nf
  rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul]),
    Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  ring

lemma nf_zero : nf (0 : ℕ →₀ R) 0 = 0 := by simp [nf]

lemma nodeToLaurent_mem_ker {p : MvPolynomial (Fin 2) R} (hp : p ∈ nodeIdeal q) :
    nodeToLaurent q p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨c, rfl⟩ := hp
  have : nodeToLaurent q (X 0 * X 1 - MvPolynomial.C q) = 0 := by
    simp only [nodeToLaurent, map_sub, map_mul, aeval_X, aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_left_comm, ← T_add]
    simp [← LaurentPolynomial.C_eq_algebraMap]
  rw [map_mul, this, zero_mul]

lemma monomial_reduce (a b : ℕ) (c : R) :
    MvPolynomial.C c * X 0 ^ (a + b) * X 1 ^ b
      - MvPolynomial.C (c * q ^ b) * X 0 ^ a ∈ nodeIdeal q := by
  rw [Ideal.mem_span_singleton]
  have h := sub_dvd_pow_sub_pow (X 0 * X 1 : MvPolynomial (Fin 2) R) (MvPolynomial.C q) b
  obtain ⟨d, hd⟩ := h
  refine ⟨MvPolynomial.C c * X 0 ^ a * d, ?_⟩
  rw [map_mul, map_pow]
  linear_combination (MvPolynomial.C c * X 0 ^ a) * hd

lemma monomial_reduce' (a b : ℕ) (c : R) :
    MvPolynomial.C c * X 0 ^ a * X 1 ^ (a + b + 1)
      - MvPolynomial.C (c * q ^ a) * X 1 ^ (b + 1) ∈ nodeIdeal q := by
  rw [Ideal.mem_span_singleton]
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (X 0 * X 1 : MvPolynomial (Fin 2) R) (MvPolynomial.C q) a
  refine ⟨MvPolynomial.C c * X 1 ^ (b + 1) * d, ?_⟩
  rw [map_mul, map_pow]
  linear_combination (MvPolynomial.C c * X 1 ^ (b + 1)) * hd

/-- Every polynomial is congruent modulo `(xy - q)` to a normal form. -/
lemma exists_nf (p : MvPolynomial (Fin 2) R) :
    ∃ f g : ℕ →₀ R, p - nf f g ∈ nodeIdeal q := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have hu : MvPolynomial.monomial u c = MvPolynomial.C c * X 0 ^ (u 0) * X 1 ^ (u 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
    rw [hu]
    rcases le_or_gt (u 1) (u 0) with h | h
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
      refine ⟨Finsupp.single a (c * q ^ (u 1)), 0, ?_⟩
      have := monomial_reduce q a (u 1) c
      rw [show u 0 = a + u 1 by omega]
      simp only [nf, Finsupp.sum_zero_index, add_zero]
      rw [Finsupp.sum_single_index (by simp)]
      exact this
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt h
      refine ⟨0, Finsupp.single b (c * q ^ (u 0)), ?_⟩
      have := monomial_reduce' q (u 0) b c
      rw [hb]
      simp only [nf, Finsupp.sum_zero_index, zero_add]
      rw [Finsupp.sum_single_index (by simp)]
      rw [show u 0 + b + 1 = u 0 + b + 1 from rfl] at this
      exact this
  | add p p' hp hp' =>
    obtain ⟨f, g, h⟩ := hp
    obtain ⟨f', g', h'⟩ := hp'
    refine ⟨f + f', g + g', ?_⟩
    rw [nf_add]
    have := Ideal.add_mem _ h h'
    convert this using 1; ring

lemma nodeToLaurent_nf_apply (f g : ℕ →₀ R) (m : ℤ) :
    (nodeToLaurent q (nf f g)).coeff m =
      f.sum (fun n c => if (n : ℤ) = m then c else 0)
        + g.sum (fun n c => if (-((n : ℤ) + 1)) = m then c * q ^ (n + 1) else 0) := by
  have hCT : ∀ (c : R) (n : ℤ), (LaurentPolynomial.C c * T n : R[T;T⁻¹]).coeff m
      = if n = m then c else 0 := by
    intro c n; rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]; exact Finsupp.single_apply
  have h1 : ∀ (n : ℕ) (c : R), nodeToLaurent q (MvPolynomial.C c * X 0 ^ n)
      = LaurentPolynomial.C c * T (n : ℤ) := by
    intro n c
    simp only [nodeToLaurent, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero]
    rw [← LaurentPolynomial.C_eq_algebraMap, T_pow, mul_one]
  have h2 : ∀ (n : ℕ) (c : R), nodeToLaurent q (MvPolynomial.C c * X 1 ^ (n + 1))
      = LaurentPolynomial.C (c * q ^ (n + 1)) * T (-((n : ℤ) + 1)) := by
    intro n c
    simp only [nodeToLaurent, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [← LaurentPolynomial.C_eq_algebraMap, mul_pow, T_pow,
      show ((n + 1 : ℕ) : ℤ) * -1 = -((n : ℤ) + 1) by push_cast; ring]
    ring
  unfold nf
  rw [map_add, map_finsuppSum, map_finsuppSum]
  simp only [h1, h2]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [hCT]

variable {q}

/-- The kernel of `x ↦ T`, `y ↦ q T⁻¹` is exactly `(xy - q)` when `q` is a nonzerodivisor. -/
theorem nodeToLaurent_ker (hq : q ∈ nonZeroDivisors R) :
    RingHom.ker (nodeToLaurent q) = nodeIdeal q := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker] at hp
    obtain ⟨f, g, hfg⟩ := exists_nf q p
    have hnf : nodeToLaurent q (nf f g) = 0 := by
      have := nodeToLaurent_mem_ker q hfg
      rw [map_sub, hp, zero_sub, neg_eq_zero] at this
      exact this
    have hf : f = 0 := by
      ext k
      have := congrArg (fun F : R[T;T⁻¹] => F.coeff (k : ℤ)) hnf
      simp only [nodeToLaurent_nf_apply] at this
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_eq_single k, Finset.sum_eq_zero] at this
      · simpa using this
      · intro n _; rw [if_neg (by omega)]
      · intro n _ hn; rw [if_neg (by exact_mod_cast hn)]
      · intro hk; simp [Finsupp.notMem_support_iff.mp hk]
    have hg : g = 0 := by
      ext k
      have := congrArg (fun F : R[T;T⁻¹] => F.coeff (-((k : ℤ) + 1))) hnf
      simp only [nodeToLaurent_nf_apply] at this
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_eq_zero, Finset.sum_eq_single k] at this
      · have hk : g k * q ^ (k + 1) = 0 := by simpa using this
        exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hq _)).mp hk
      · intro n _ hn; rw [if_neg (by omega)]
      · intro hk; simp [Finsupp.notMem_support_iff.mp hk]
      · intro n _; rw [if_neg (by omega)]
    have : p - nf f g = p := by rw [hf, hg, nf_zero, sub_zero]
    rw [← this]; exact hfg
  · intro hp
    exact nodeToLaurent_mem_ker q hp

/-- The induced map `A = R[x,y]/(xy-q) → R[T,T⁻¹]`. -/
noncomputable def nodeChartToLaurent (q : R) : NodeChart q →ₐ[R] R[T;T⁻¹] :=
  Ideal.Quotient.liftₐ (nodeIdeal q) (nodeToLaurent q) (fun _ h => nodeToLaurent_mem_ker q h)

theorem nodeChart_injective (hq : q ∈ nonZeroDivisors R) :
    Function.Injective (nodeChartToLaurent q) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : nodeToLaurent q p = 0 := ha
  rw [Ideal.Quotient.eq_zero_iff_mem, ← nodeToLaurent_ker hq]
  exact this

/-- Torsion-freeness of the node chart over a domain (`r ≠ 0`, `r • a = 0` forces `a = 0`). -/
theorem nodeChart_smul_eq_zero [IsDomain R] (hq : q ≠ 0) {r : R} (hr : r ≠ 0)
    {a : NodeChart q} (h : r • a = 0) : a = 0 := by
  have hq' : q ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hq
  apply nodeChart_injective hq'
  have h2 : r • nodeChartToLaurent q a = 0 := by rw [← map_smul, h, map_zero]
  rw [map_zero]
  ext m
  have := congrArg (fun F : R[T;T⁻¹] => F.coeff m) h2
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    (mul_eq_zero.mp this).resolve_left hr

/-- Flatness of the node chart over a PID (in particular over a DVR), for any nonzero `q`. -/
theorem nodeChart_flat [IsDomain R] [IsPrincipalIdealRing R] (hq : q ≠ 0) :
    Module.Flat R (NodeChart q) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro a ha
  rw [Submodule.mem_torsion_iff] at ha
  obtain ⟨⟨r, hr⟩, hra⟩ := ha
  exact (Submodule.mem_bot R).mpr
    (nodeChart_smul_eq_zero hq (nonZeroDivisors.ne_zero hr) hra)

/-- Layer injectivity: on an `R`-torsion-free module, `π ^ r • m ∈ π ^ (r+1) M` forces
`m ∈ π M`; so multiplication by `π ^ r` identifies `M/πM` with `π^r M/π^(r+1) M`. -/
theorem layer_cancel {M : Type*} [AddCommGroup M] [Module R M]
    (htf : ∀ (r : R) (m : M), r ≠ 0 → r • m = 0 → m = 0) {π : R} (hπ : π ≠ 0) [IsDomain R]
    (r : ℕ) {m m' : M} (h : π ^ r • m = π ^ (r + 1) • m') : m = π • m' := by
  have : π ^ r • (m - π • m') = 0 := by
    rw [smul_sub, smul_smul, ← pow_succ, h, sub_self]
  exact sub_eq_zero.mp (htf _ _ (pow_ne_zero _ hπ) this)

/-- Units lift along a surjective ring map whose kernel lies in the Jacobson radical
(e.g. `R/π^(r+1) → R/π^r`, `A/π^(r+1) → A/π^r`, nilpotent kernels). -/
theorem isUnit_of_map_isUnit_of_ker_le_jacobson {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hφ : RingHom.ker φ ≤ Ideal.jacobson ⊥) {a : S} (ha : IsUnit (φ a))
    (hsurj : Function.Surjective φ) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, hb⟩ := hsurj ↑u⁻¹
  have hmem : a * b - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hb, ← hu, map_one]; simp
  have := (Ideal.mem_jacobson_bot.mp (hφ hmem)) 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

/-- Surjectivity of unit groups along such a map: the transition maps of unit systems
used in the `lim¹` arguments are surjective. -/
theorem units_map_surjective_of_ker_le_jacobson {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (hφ : RingHom.ker φ ≤ Ideal.jacobson ⊥) (hsurj : Function.Surjective φ) :
    Function.Surjective (Units.map (φ : S →* T)) := by
  intro v
  obtain ⟨a, ha⟩ := hsurj v
  have hu : IsUnit a := isUnit_of_map_isUnit_of_ker_le_jacobson φ hφ (by rw [ha]; exact v.isUnit)
    hsurj
  refine ⟨hu.unit, Units.ext ?_⟩
  simp [ha]

end GateAKernels.NodeThickness

/- Local4.32 audits: algebraic node leaves ONLY, not completed-chart/Pic/source binding. -/
#print axioms GateAKernels.NodeThickness.nodeToLaurent_ker
#print axioms GateAKernels.NodeThickness.nodeChart_injective
#print axioms GateAKernels.NodeThickness.nodeChart_smul_eq_zero
#print axioms GateAKernels.NodeThickness.nodeChart_flat
#print axioms GateAKernels.NodeThickness.layer_cancel
#print axioms GateAKernels.NodeThickness.isUnit_of_map_isUnit_of_ker_le_jacobson
#print axioms GateAKernels.NodeThickness.units_map_surjective_of_ker_le_jacobson
