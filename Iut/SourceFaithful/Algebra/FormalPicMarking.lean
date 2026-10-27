import Iut.SourceFaithful.Algebra.NodalChainKernels
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Part 2 (formal-pic-marking): algebraic kernels for the complete-DVR infinite formal chain

Chain orientation (as specified): charts `U_i = Spf R⟨x_i,y_i⟩/(x_i y_i - q)`, formal `D(x_i)`
glued to formal `D(y_{i+1})` by `y_{i+1} = x_i⁻¹`, hence `x_{i+1} = q x_i`, `y_i = q y_{i+1}`.
The line `T` has chart frames `e_{i+1} = x_i e_i`.

Everything here is a ring/group-level kernel.  The formal-scheme statements that these kernels
feed are derived in prose in `GateA_FormalPicMarking_Report.md`.
-/

noncomputable section

namespace GateAKernels.FormalPicMarking

/-! ## 1. The quadratic vertical divisor: local equations, overlaps, canonical section -/

section Divisor

variable {A : Type*} [CommRing A]

/-- The local equation `f_i` of `D = Σ m i² C_i` in the chart coordinates `(x, y) = (x_i, y_i)`:
`f_i = q^(i²) y_i^(2i+1)` for `i ≥ 0` and `f_i = q^((i+1)²) x_i^(-2i-1)` for `i < 0`
(for `i = -(n+1)` this reads `q^(n²) x_i^(2n+1)`). -/
def fEq (q x y : A) : ℤ → A
  | Int.ofNat n => q ^ (n ^ 2) * y ^ (2 * n + 1)
  | Int.negSucc n => q ^ (n ^ 2) * x ^ (2 * n + 1)

/-- **Overlap identity** `f_i = x_i² f_{i+1}` on `U_i ∩ U_{i+1}`, where `x_i` is invertible
with inverse `u`, `y_i = q u`, `x_{i+1} = q x_i`, `y_{i+1} = u`. -/
theorem fEq_overlap (q x u : A) (hxu : x * u = 1) (i : ℤ) :
    fEq q x (q * u) i = x ^ 2 * fEq q (q * x) u (i + 1) := by
  rcases i with n | n
  · have h1 : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    rw [h1]
    simp only [fEq]
    linear_combination (-(q ^ (n ^ 2 + 2 * n + 1)) * u ^ (2 * n + 1) * (x * u + 1)) * hxu
  · rcases n with _ | k
    · have h1 : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
      rw [h1]
      simp only [fEq]
      linear_combination (-x) * hxu
    · have h1 : (Int.negSucc (k + 1) + 1 : ℤ) = Int.negSucc k := by omega
      rw [h1]
      simp only [fEq]
      ring

/-- The canonical section of `O(D) ≅ T²`: with `T²`-frames `E_{i+1} = x_i² E_i`, the local
sections `f_i • E_i` glue. -/
theorem canonicalSection_glues {M : Type*} [AddCommGroup M] [Module A M]
    (q x u : A) (hxu : x * u = 1) (i : ℤ) (E E' : M) (hE : E' = x ^ 2 • E) :
    fEq q x (q * u) i • E = fEq q (q * x) u (i + 1) • E' := by
  rw [hE, smul_smul, fEq_overlap q x u hxu i, mul_comm]

/-- Value at the smooth section `P0 : x_0 = 1, y_0 = q`: `f_0(P0) = q` (not a unit). -/
theorem fEq_zero_at_P0 (q : A) : fEq q 1 q 0 = q := by
  simp [fEq]

/-- Multiplicities: along a component on which `v(x) = a`, `v(y) = b`, `v(q) = m`
(any additive valuation), `v(f_i)` is computed from the exponents. -/
theorem val_fEq (v : AddValuation A (WithTop ℤ)) (q x y : A) (m a b : ℤ)
    (hq : v q = m) (hx : v x = a) (hy : v y = b) (i : ℤ) :
    v (fEq q x y i) = ((if 0 ≤ i then m * i ^ 2 + (2 * i + 1) * b
      else m * (i + 1) ^ 2 + (-2 * i - 1) * a : ℤ) : WithTop ℤ) := by
  rcases i with n | n
  · simp only [fEq, AddValuation.map_mul, AddValuation.map_pow, hq, hy]
    have : (0 : ℤ) ≤ Int.ofNat n := by simp
    rw [if_pos this]
    norm_cast
    simp only [Int.ofNat_eq_natCast]
    ring_nf
  · simp only [fEq, AddValuation.map_mul, AddValuation.map_pow, hq, hx]
    have : ¬ (0 : ℤ) ≤ Int.negSucc n := by simp
    rw [if_neg this]
    norm_cast
    push_cast
    rw [Int.negSucc_eq]
    ring_nf

/-- Along `C_i` (the `y_i`-axis: `v(x_i) = m`, `v(y_i) = 0`) the multiplicity is `m i²`. -/
theorem val_fEq_Ci (v : AddValuation A (WithTop ℤ)) (q x y : A) (m : ℤ)
    (hq : v q = m) (hx : v x = m) (hy : v y = 0) (i : ℤ) :
    v (fEq q x y i) = ((m * i ^ 2 : ℤ) : WithTop ℤ) := by
  rw [val_fEq v q x y m m 0 hq hx hy i]
  congr 1
  split_ifs <;> ring

/-- Along `C_{i+1}` (the `x_i`-axis: `v(x_i) = 0`, `v(y_i) = m`) the multiplicity is
`m (i+1)²`. -/
theorem val_fEq_Ci_succ (v : AddValuation A (WithTop ℤ)) (q x y : A) (m : ℤ)
    (hq : v q = m) (hx : v x = 0) (hy : v y = m) (i : ℤ) :
    v (fEq q x y i) = ((m * (i + 1) ^ 2 : ℤ) : WithTop ℤ) := by
  rw [val_fEq v q x y m 0 m hq hx hy i]
  congr 1
  split_ifs <;> ring

/-- Intersection-number consistency check (ℚ-valued intersection numbers on the
`A_{m-1}`-singular chain: `C_i² = -2/m`, `C_i·C_{i±1} = 1/m`): `D·C_i = 2`. -/
theorem D_dot_Ci (m : ℚ) (hm : m ≠ 0) (i : ℚ) :
    m * (i - 1) ^ 2 * (1 / m) + m * i ^ 2 * (-2 / m) + m * (i + 1) ^ 2 * (1 / m) = 2 := by
  field_simp
  ring

end Divisor

/-! ## 2. Global functions: `Γ(C, O) = R`

A function on `U_i` has a unique normal form `Σ_{n≥0} a_n x_i^n + Σ_{n≥0} b_n y_i^(n+1)`.
Its image in `O(U_i ∩ U_{i+1}) = R⟨x_i^{±1}⟩` has `x_i^n`-coefficient `a_n` (`n ≥ 0`) and
`x_i^{-(n+1)}`-coefficient `q^(n+1) b_n`; the image of a function on `U_{i+1}` (normal form in
`x_{i+1}, y_{i+1}`) has `x_i^n`-coefficient `q^n a'_n` and `x_i^{-(n+1)}`-coefficient `b'_n`.
-/

section Gamma

variable {R : Type*} [CommRing R]

/-- Laurent coefficients (in `x_i`) of a `U_i`-function restricted to `U_i ∩ U_{i+1}`. -/
def resLeft (q : R) (f : (ℕ → R) × (ℕ → R)) : ℤ → R
  | Int.ofNat n => f.1 n
  | Int.negSucc n => q ^ (n + 1) * f.2 n

/-- Laurent coefficients (in `x_i`) of a `U_{i+1}`-function restricted to `U_i ∩ U_{i+1}`. -/
def resRight (q : R) (f : (ℕ → R) × (ℕ → R)) : ℤ → R
  | Int.ofNat n => q ^ n * f.1 n
  | Int.negSucc n => f.2 n

/-- **`Γ(C,O) = R` (coefficient form).**  If `R` is `q`-adically separated, a family of chart
functions compatible on all overlaps of the bi-infinite chain is a single constant. -/
theorem global_sections_const (q : R) (hsep : ∀ a : R, (∀ k : ℕ, q ^ k ∣ a) → a = 0)
    (F : ℤ → (ℕ → R) × (ℕ → R)) (hF : ∀ i, resLeft q (F i) = resRight q (F (i + 1))) :
    ∃ r : R, ∀ i, F i = (fun n => if n = 0 then r else 0, fun _ => 0) := by
  have ha : ∀ i n, (F i).1 n = q ^ n * (F (i + 1)).1 n := fun i n =>
    congrFun (hF i) (Int.ofNat n)
  have hb : ∀ i n, (F (i + 1)).2 n = q ^ (n + 1) * (F i).2 n := fun i n =>
    (congrFun (hF i) (Int.negSucc n)).symm
  have ha' : ∀ (k : ℕ) i n, (F i).1 n = q ^ (n * k) * (F (i + k)).1 n := by
    intro k
    induction k with
    | zero => intro i n; simp
    | succ k ih =>
      intro i n
      rw [ih i n, ha (i + k) n]
      have : (i + (k : ℤ) + 1) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, ← mul_assoc, ← pow_add]
      ring_nf
  have hb' : ∀ (k : ℕ) i n, (F i).2 n = q ^ ((n + 1) * k) * (F (i - k)).2 n := by
    intro k
    induction k with
    | zero => intro i n; simp
    | succ k ih =>
      intro i n
      have e : i - (k : ℤ) = (i - ((k + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      rw [ih i n, e, hb, ← mul_assoc, ← pow_add]
      ring_nf
  have a_zero : ∀ i n, n ≠ 0 → (F i).1 n = 0 := by
    intro i n hn
    apply hsep
    intro k
    rw [ha' k i n]
    exact Dvd.dvd.mul_right (pow_dvd_pow q (by nlinarith [Nat.one_le_iff_ne_zero.mpr hn])) _
  have b_zero : ∀ i n, (F i).2 n = 0 := by
    intro i n
    apply hsep
    intro k
    rw [hb' k i n]
    exact Dvd.dvd.mul_right (pow_dvd_pow q (by nlinarith)) _
  have a0 : ∀ i, (F (i + 1)).1 0 = (F i).1 0 := fun i => by simpa using (ha i 0).symm
  have a0' : ∀ i, (F i).1 0 = (F 0).1 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ j ih => rw [a0, ih]
    | pred j ih =>
      have := a0 (-(j : ℤ) - 1)
      simp only [sub_add_cancel] at this
      rw [← this, ih]
  refine ⟨(F 0).1 0, fun i => Prod.ext (funext fun n => ?_) (funext fun n => b_zero i n)⟩
  by_cases hn : n = 0
  · subst hn; simp [a0' i]
  · simp [hn, a_zero i n hn]

/-- Conversely constants are compatible, so `Γ(C,O) = R` exactly. -/
theorem const_compatible (q r : R) :
    resLeft q (fun n => if n = 0 then r else 0, fun _ => 0) =
      resRight q (fun n => if n = 0 then r else 0, fun _ => 0) := by
  funext n
  rcases n with n | n
  · by_cases h : n = 0 <;> simp [resLeft, resRight, h]
  · simp [resLeft, resRight]

/-- The separation hypothesis holds for a nonunit `q` in a noetherian local ring
(in particular `q = u π^m`, `m ≥ 1`, in a DVR), by Krull's intersection theorem. -/
theorem sep_of_local (q : R) [IsNoetherianRing R] [IsLocalRing R] (hq : q ∈ IsLocalRing.maximalIdeal R) :
    ∀ a : R, (∀ k : ℕ, q ^ k ∣ a) → a = 0 := by
  intro a ha
  have hI : Ideal.span {q} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (IsLocalRing.mem_maximalIdeal q).mp hq
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {q}) hI
  have hmem : a ∈ ⨅ i, Ideal.span {q} ^ i := by
    rw [Ideal.mem_iInf]
    intro i
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ha i
  rw [this] at hmem
  simpa using hmem

end Gamma

/-! ## 3. Formal limit: chartwise convergent frame corrections (no `lim¹` in trivializations)

Abstract setting: chart rings `A i` (`= Γ(U_i, O)`), overlap rings `B i` (`= Γ(U_i ∩ U_{i+1}, O)`),
restriction maps `α i : A i → B i` (from `U_i`) and `β i : A (i+1) → B i` (from `U_{i+1}`), all
`R`-algebra maps.  There are no triple overlaps, so a family of transition elements `c i`
(with `e_{i+1} = c_i e_i`) is an arbitrary family; changing frames by units `Λ i` replaces
`c i` by `β(Λ_{i+1}) c_i α(Λ_i)⁻¹`.  The hypothesis `hsplit` is the additive statement
`H¹(C_1, O_{C_1}) = 0` (special fibre), lifted from `A i / w` to `A i`.
-/

section FormalLimit

variable {R : Type*} [CommRing R] (w : R)

/-- The ideal generated by `w` in an `R`-algebra. -/
abbrev wI (S : Type*) [CommRing S] [Algebra R S] : Ideal S := Ideal.span {algebraMap R S w}

theorem mem_wI_pow_iff {S : Type*} [CommRing S] [Algebra R S]
    (r : ℕ) (x : S) :
    x ∈ wI w S ^ r ↔ ∃ y, x = algebraMap R S w ^ r * y := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩

theorem map_mem_wI_pow {S S' : Type*} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (f : S →ₐ[R] S') (r : ℕ) {x : S} (hx : x ∈ wI w S ^ r) : f x ∈ wI w S' ^ r := by
  obtain ⟨y, rfl⟩ := (mem_wI_pow_iff w r x).mp hx
  exact (mem_wI_pow_iff w r _).mpr ⟨f y, by rw [map_mul, map_pow, AlgHom.commutes]⟩

theorem mem_pow_smul_top_iff' {S : Type*} [CommRing S] (I : Ideal S) (r : ℕ) (x : S) :
    x ∈ I ^ r • (⊤ : Submodule S S) ↔ x ∈ I ^ r := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- In a `w`-adically complete ring, `1 + (w)` consists of units. -/
theorem isUnit_of_sub_one_mem {S : Type*} [CommRing S] [Algebra R S]
    [IsAdicComplete (wI w S) S] {x : S} (hx : x - 1 ∈ wI w S) : IsUnit x := by
  have := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ hx) 1
  simpa using this

/-- In a `w`-adically complete ring, a unit plus an element of `(w)` is a unit. -/
theorem isUnit_add_of_mem {S : Type*} [CommRing S] [Algebra R S]
    [IsAdicComplete (wI w S) S] {u j : S} (hu : IsUnit u) (hj : j ∈ wI w S) : IsUnit (u + j) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : (u + j) * v - 1 ∈ wI w S := by
    have : (u + j) * v - 1 = j * v := by linear_combination hv
    rw [this]; exact Ideal.mul_mem_right _ _ hj
  exact isUnit_of_mul_isUnit_left (isUnit_of_sub_one_mem w h1)

variable {A B : ℤ → Type*} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
  [∀ i, Algebra R (A i)] [∀ i, Algebra R (B i)]

/-- One level of the induction: a transition family `≡ 1 mod w^r` (`r ≥ 1`) is corrected to
`≡ 1 mod w^(r+1)` by chart units `μ i ≡ 1 mod w^r`.  Only `hsplit` (additive `H¹ = 0`
modulo `w`) is used. -/
theorem formal_step (α : ∀ i, A i →ₐ[R] B i) (β : ∀ i, A (i + 1) →ₐ[R] B i)
    (hsplit : ∀ h : ∀ i, B i, ∃ g : ∀ i, A i,
      ∀ i, h i - (β i (g (i + 1)) - α i (g i)) ∈ wI w (B i))
    (r : ℕ) (hr : 1 ≤ r) (c : ∀ i, B i) (hc : ∀ i, c i - 1 ∈ wI w (B i) ^ r) :
    ∃ μ : ∀ i, A i, (∀ i, μ i - 1 ∈ wI w (A i) ^ r) ∧
      ∀ i, c i * α i (μ i) - β i (μ (i + 1)) ∈ wI w (B i) ^ (r + 1) := by
  choose h hh using fun i => (mem_wI_pow_iff w r _).mp (hc i)
  obtain ⟨g, hg⟩ := hsplit h
  choose t ht using fun i =>
    (mem_wI_pow_iff w 1 (h i - (β i (g (i + 1)) - α i (g i)))).mp (by rw [pow_one]; exact hg i)
  refine ⟨fun i => 1 + algebraMap R (A i) w ^ r * g i, fun i => ?_, fun i => ?_⟩
  · exact (mem_wI_pow_iff w r _).mpr ⟨g i, by ring⟩
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    refine (mem_wI_pow_iff w _ _).mpr
      ⟨t i + algebraMap R (B i) w ^ s * h i * α i (g i), ?_⟩
    have hci : c i = 1 + algebraMap R (B i) w ^ (s + 1) * h i := by
      linear_combination hh i
    simp only [map_add, map_one, map_mul, map_pow, AlgHom.commutes, hci]
    have := ht i
    simp only [pow_one] at this
    linear_combination (algebraMap R (B i) w ^ (s + 1)) * this

/-- **Formal coboundary theorem.**  If the chart rings are `w`-adically complete, the overlap
rings `w`-adically separated, and `H¹(C_1, O) = 0` holds in the lifted form `hsplit`, then every
transition family `c ≡ 1 mod w` is a coboundary of chart units: there are units `Λ i ≡ 1 mod w`
with `c i · α(Λ i) = β(Λ (i+1))` for all `i ∈ ℤ`.  The infinite product of corrections converges
separately in each chart ring `A i`; the non-quasi-compact index set `ℤ` never enters a limit. -/
theorem formal_coboundary (α : ∀ i, A i →ₐ[R] B i) (β : ∀ i, A (i + 1) →ₐ[R] B i)
    [hA : ∀ i, IsAdicComplete (wI w (A i)) (A i)] (hB : ∀ i, IsHausdorff (wI w (B i)) (B i))
    (hsplit : ∀ h : ∀ i, B i, ∃ g : ∀ i, A i,
      ∀ i, h i - (β i (g (i + 1)) - α i (g i)) ∈ wI w (B i))
    (c : ∀ i, B i) (hc : ∀ i, c i - 1 ∈ wI w (B i)) :
    ∃ Λ : ∀ i, A i, (∀ i, IsUnit (Λ i)) ∧ (∀ i, Λ i - 1 ∈ wI w (A i)) ∧
      ∀ i, c i * α i (Λ i) = β i (Λ (i + 1)) := by
  -- invariant at level `r`
  let Good : ℕ → (∀ i, A i) → Prop := fun r Λ =>
    (∀ i, Λ i - 1 ∈ wI w (A i)) ∧ ∀ i, c i * α i (Λ i) - β i (Λ (i + 1)) ∈ wI w (B i) ^ (r + 1)
  have key : ∀ r Λ, Good r Λ → ∃ Λ', Good (r + 1) Λ' ∧ ∀ i, Λ' i - Λ i ∈ wI w (A i) ^ (r + 1) := by
    intro r Λ ⟨h1, h2⟩
    have hu : ∀ i, IsUnit (β i (Λ (i + 1))) := fun i =>
      (isUnit_of_sub_one_mem w (h1 (i + 1))).map (β i)
    choose v hv using fun i => (hu i).exists_right_inv
    obtain ⟨μ, hμ1, hμ2⟩ := formal_step w α β hsplit (r + 1) (by omega)
      (fun i => c i * α i (Λ i) * v i) (fun i => by
        have : c i * α i (Λ i) * v i - 1 = (c i * α i (Λ i) - β i (Λ (i + 1))) * v i := by
          linear_combination hv i
        rw [this]; exact Ideal.mul_mem_right _ _ (h2 i))
    refine ⟨fun i => Λ i * μ i, ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
    · have : Λ i * μ i - 1 = Λ i * (μ i - 1) + (Λ i - 1) := by ring
      rw [this]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (h1 i)
      exact Ideal.pow_le_self (by omega) (hμ1 i)
    · have e : c i * α i (Λ i * μ i) - β i (Λ (i + 1) * μ (i + 1)) =
          β i (Λ (i + 1)) * (c i * α i (Λ i) * v i * α i (μ i) - β i (μ (i + 1))) := by
        simp only [map_mul]
        linear_combination (-(c i * α i (Λ i) * α i (μ i))) * hv i
      rw [e]; exact Ideal.mul_mem_left _ _ (hμ2 i)
    · have : Λ i * μ i - Λ i = Λ i * (μ i - 1) := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ (hμ1 i)
  choose! next hnext using key
  let seq : ℕ → ∀ i, A i := fun r => Nat.rec (1 : ∀ i, A i) (fun r Λ => next r Λ) r
  have hseq_succ : ∀ r, seq (r + 1) = next r (seq r) := fun r => rfl
  have hgood : ∀ r, Good r (seq r) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun i => by simp [seq], fun i => ?_⟩
      simpa [seq] using hc i
    | succ r ih => rw [hseq_succ]; exact (hnext r _ ih).1
  have hdiff : ∀ r i, seq (r + 1) i - seq r i ∈ wI w (A i) ^ (r + 1) := fun r i => by
    rw [hseq_succ]; exact (hnext r _ (hgood r)).2 i
  have hcauchy : ∀ i m n, m ≤ n → seq n i - seq m i ∈ wI w (A i) ^ m := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : seq (n + 1) i - seq m i = (seq (n + 1) i - seq n i) + (seq n i - seq m i) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hdiff n i)) ih
  have hlim : ∀ i, ∃ L, ∀ n, seq n i ≡ L [SMOD (wI w (A i)) ^ n • (⊤ : Submodule (A i) (A i))] :=
    fun i => (hA i).toIsPrecomplete.prec (fun {m n} hmn => by
      rw [SModEq.sub_mem, mem_pow_smul_top_iff', ← neg_sub]
      exact neg_mem_iff.mpr (hcauchy i m n hmn))
  choose L hL using hlim
  have hL' : ∀ i n, L i - seq n i ∈ wI w (A i) ^ n := fun i n => by
    have := hL i n
    rw [SModEq.sub_mem, mem_pow_smul_top_iff', ← neg_sub] at this
    exact neg_mem_iff.mp this
  have hL1 : ∀ i, L i - 1 ∈ wI w (A i) := fun i => by
    have : L i - 1 = (L i - seq 1 i) + (seq 1 i - 1) := by ring
    rw [this]
    exact Ideal.add_mem _ (by simpa using hL' i 1) ((hgood 1).1 i)
  refine ⟨L, fun i => isUnit_of_sub_one_mem w (hL1 i), hL1, fun i => ?_⟩
  rw [← sub_eq_zero]
  apply (hB i).haus
  intro n
  rw [SModEq.sub_mem, sub_zero, mem_pow_smul_top_iff']
  have e : c i * α i (L i) - β i (L (i + 1)) =
      c i * α i (L i - seq n i) - β i (L (i + 1) - seq n (i + 1)) +
        (c i * α i (seq n i) - β i (seq n (i + 1))) := by
    simp only [map_sub]; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ?_) ?_) ?_
  · exact map_mem_wI_pow w (α i) n (hL' i n)
  · exact map_mem_wI_pow w (β i) n (hL' (i + 1) n)
  · exact Ideal.pow_le_pow_right (by omega) ((hgood n).2 i)

/-- **Degree-zero transitions are formal coboundaries.**  If each transition is congruent mod `w`
to a constant unit `a i ∈ R^*` (this is what multidegree `0` means after lifting the residual
constant `ā_i ∈ k^*` to `R^*`), then it is a coboundary of chart units.  The constants are
removed by the path potential along `ℤ` (`GateAKernels.NodalChain.exists_path_potential`), the
rest by `formal_coboundary`. -/
theorem formal_coboundary_degree_zero (α : ∀ i, A i →ₐ[R] B i) (β : ∀ i, A (i + 1) →ₐ[R] B i)
    [hA : ∀ i, IsAdicComplete (wI w (A i)) (A i)] (hB : ∀ i, IsHausdorff (wI w (B i)) (B i))
    (hsplit : ∀ h : ∀ i, B i, ∃ g : ∀ i, A i,
      ∀ i, h i - (β i (g (i + 1)) - α i (g i)) ∈ wI w (B i))
    (a : ℤ → Rˣ) (c : ∀ i, B i) (hc : ∀ i, c i - algebraMap R (B i) (a i : R) ∈ wI w (B i)) :
    ∃ Λ : ∀ i, A i, (∀ i, IsUnit (Λ i)) ∧ ∀ i, c i * α i (Λ i) = β i (Λ (i + 1)) := by
  obtain ⟨P, -, hP⟩ := GateAKernels.NodalChain.exists_path_potential a
  have hPu : ∀ i, (a i : R) * (P i : R) * ((P (i + 1))⁻¹ : Rˣ) = 1 := fun i => by
    rw [← Units.val_mul, ← Units.val_mul, ← hP, mul_inv_cancel, Units.val_one]
  obtain ⟨Λ', hΛu, -, hΛ⟩ := formal_coboundary w α β hB hsplit
    (fun i => c i * algebraMap R (B i) ((P i : R) * ((P (i + 1))⁻¹ : Rˣ))) (fun i => by
      have e : c i * algebraMap R (B i) ((P i : R) * ((P (i + 1))⁻¹ : Rˣ)) - 1 =
          (c i - algebraMap R (B i) (a i : R)) *
            algebraMap R (B i) ((P i : R) * ((P (i + 1))⁻¹ : Rˣ)) := by
        have := congrArg (algebraMap R (B i)) (hPu i)
        simp only [map_mul, map_one] at this ⊢
        linear_combination this
      rw [e]; exact Ideal.mul_mem_right _ _ (hc i))
  refine ⟨fun i => algebraMap R (A i) (P i : R) * Λ' i, fun i => ?_, fun i => ?_⟩
  · exact ((P i).isUnit.map (algebraMap R (A i))).mul (hΛu i)
  · have h1 := hΛ i
    have h2 : (P (i + 1) : R) * ((P (i + 1))⁻¹ : Rˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h3 := congrArg (algebraMap R (B i)) h2
    simp only [map_mul, AlgHom.commutes, map_one] at h1 h3 ⊢
    linear_combination (algebraMap R (B i) (P (i + 1) : R)) * h1 +
      (-(c i * algebraMap R (B i) (P i : R) * (α i) (Λ' i))) * h3

/-- **Effectivity of transition units.**  A `w`-adically Cauchy sequence of elements whose
level-`1` term is a unit converges to a unit (inverse limits of compatible finite-level
transition units are units of the overlap ring). -/
theorem isUnit_of_limit {S : Type*} [CommRing S] [Algebra R S] [hS : IsAdicComplete (wI w S) S]
    (f : ℕ → S) (hf : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (wI w S) ^ m • (⊤ : Submodule S S)])
    (h1 : IsUnit (f 1)) :
    ∃ L, (∀ n, f n ≡ L [SMOD (wI w S) ^ n • (⊤ : Submodule S S)]) ∧ IsUnit L := by
  obtain ⟨L, hL⟩ := hS.toIsPrecomplete.prec hf
  refine ⟨L, hL, ?_⟩
  have := hL 1
  rw [SModEq.sub_mem, mem_pow_smul_top_iff', pow_one] at this
  have e : L = f 1 + -(f 1 - L) := by ring
  rw [e]
  exact isUnit_add_of_mem w h1 (neg_mem_iff.mpr this)

end FormalLimit

/-! ## 4. Compatible isomorphisms across thickenings: where `(R/π^(r+1))^* → (R/π^r)^*` is used

Two lines with level-wise isomorphisms `φ_r : L_r ≅ L'_r` (not assumed compatible): the
discrepancy `φ_r⁻¹ ∘ φ_{r+1}|_{C_r}` is an automorphism of `L_r`, i.e. an element `d r` of
`Γ(C_r, O^*) = (R/π^r)^*`.  Corrections `ε r` making `φ_r ∘ ε_r` compatible exist when the
transition maps of the tower of global unit groups are surjective. -/

section MittagLeffler

theorem ml_correction {G : ℕ → Type*} [∀ r, Group (G r)] (p : ∀ r, G (r + 1) →* G r)
    (hp : ∀ r, Function.Surjective (p r)) (d : ∀ r, G r) :
    ∃ ε : ∀ r, G r, ε 0 = 1 ∧ ∀ r, d r * p r (ε (r + 1)) = ε r := by
  choose lift hlift using hp
  let ε : ∀ r, G r := fun r => Nat.rec (motive := fun r => G r) 1
    (fun r e => lift r ((d r)⁻¹ * e)) r
  refine ⟨ε, rfl, fun r => ?_⟩
  show d r * p r (lift r ((d r)⁻¹ * ε r)) = ε r
  rw [hlift, mul_inv_cancel_left]

/-- Surjectivity of `(R/π^(r+1))^* → (R/π^r)^*` for a local ring `R`: every unit of a
proper quotient lifts to a unit of `R`. -/
theorem units_quotient_surjective {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hI : I ≠ ⊤) : Function.Surjective (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)) := by
  haveI : IsLocalHom (Ideal.Quotient.mk I) := by
    constructor
    intro a ha
    by_contra hna
    have hm : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hb
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have : (1 : R) = a * b' - (a * b' - 1) := by ring
      rw [this]
      refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hm) ?_
      exact IsLocalRing.le_maximalIdeal hI hb
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1)
  exact IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective this

end MittagLeffler

/-! ## 5. Fibre-frame normalization and the power-marking discrepancy -/

section Marking

/-- **Unique basis-preserving isomorphism.**  `X` = isomorphisms `L ≅ L'` (a torsor under
`G = Γ(C,O^*) = R^*`), `Y` = `R`-linear isomorphisms of the fibres at `P0` (also a `G`-torsor),
`ev` = restriction to the fibre, `G`-equivariant.  Then for every fibre isomorphism `y`
(e.g. the one sending `e(P0) ↦ e'(P0)`) there is exactly one global `φ` with `ev φ = y`. -/
theorem unique_fibre_normalized {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (hX : ∀ x x' : X, ∃ g : G, g • x = x') (hY : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (ev : X → Y) (hev : ∀ (g : G) x, ev (g • x) = g • ev x)
    (hYt : ∀ y y' : Y, ∃ g : G, g • y = y') (x0 : X) (y : Y) : ∃! x : X, ev x = y := by
  obtain ⟨g, hg⟩ := hYt (ev x0) y
  refine ⟨g • x0, ?_, fun x hx => ?_⟩
  · show ev (g • x0) = y
    rw [hev, hg]
  obtain ⟨h, rfl⟩ := hX x0 x
  rw [hev] at hx
  have : (g⁻¹ * h) • ev x0 = ev x0 := by rw [mul_smul, hx, ← hg, inv_smul_smul]
  have := hY _ _ this
  rw [inv_mul_eq_one] at this
  rw [this]

/-- **Power-marking discrepancy.**  Fix a frame iso `α₀ : L ≅ T` and write the independently fixed
power marking as `ψ = c₀ · φ_fr(α₀)` (`c₀ ∈ G = R^*`, a global unit since `Aut = Γ(O^*)`).
Rescaling `α = λ α₀` gives `φ_fr(λ α₀) = λ^N φ_fr(α₀)`, so the discrepancy becomes
`λ^(-N) c₀`; `ψ` is a framed marking iff `c₀` has an `N`-th root in `G`. -/
theorem discrepancy_rescale {G : Type*} [CommGroup G] (N : ℕ) (c₀ lam : G) :
    (lam ^ N)⁻¹ * c₀ = 1 ↔ lam ^ N = c₀ := by
  rw [inv_mul_eq_one]

theorem framed_marking_exists_iff {G : Type*} [CommGroup G] (N : ℕ) (c₀ : G) :
    (∃ lam : G, (lam ^ N)⁻¹ * c₀ = 1) ↔ c₀ ∈ Set.range (fun lam : G => lam ^ N) := by
  simp [discrepancy_rescale]

/-- The class of the discrepancy in `G / G^N` does not depend on the chosen frame. -/
theorem discrepancy_class_invariant {G : Type*} [CommGroup G] (N : ℕ) (c₀ lam : G) :
    ∃ mu : G, (lam ^ N)⁻¹ * c₀ = mu ^ N * c₀ :=
  ⟨lam⁻¹, by rw [inv_pow]⟩

/-- **Explicit obstruction** (`R = ℤ_3`, `N = 2`, `c₀ = -1`): `-1` has no square root in `ℤ_3`,
so the corresponding fixed power marking is not a framed marking for any frame. -/
theorem no_sqrt_neg_one_Z3 : ¬ ∃ lam : ℤ_[3], lam ^ 2 = -1 := by
  rintro ⟨lam, h⟩
  have h3 : (PadicInt.toZMod (lam ^ 2) : ZMod 3) = PadicInt.toZMod (-1) := by rw [h]
  rw [map_pow, map_neg, map_one] at h3
  generalize PadicInt.toZMod lam = z at h3
  revert z; decide

theorem no_unit_sqrt_neg_one_Z3 : ¬ ∃ lam : (ℤ_[3])ˣ, lam ^ 2 = -1 := by
  rintro ⟨lam, h⟩
  exact no_sqrt_neg_one_Z3 ⟨lam, by rw [← Units.val_pow_eq_pow_val, h, Units.val_neg, Units.val_one]⟩

end Marking

end GateAKernels.FormalPicMarking
