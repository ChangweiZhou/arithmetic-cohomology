import Mathlib

/-!
# Gate A, obligation 1: the actual level constants `O_{K_N}`, `K_N = K(μ_N, q^{1/N})`

EtTh (definitions before Proposition 1.1): `Y_N` lives over `O_{K_N}` with
`K_N = K(μ_N, q^{1/N})`, the `q^{1/N}` forming ONE compatible system and `K_N ⊆ K_M` for `N ∣ M`.
This module constructs these constants inside ONE algebraic closure `Ω` of `K = Frac(A)`:

* `rootSeq p`: one coherent chain `σ_0 = p`, `σ_{k+1}^{k+1} = σ_k`, so `σ_k^{k!} = p`;
  every root used below is a power of this single chain (no independent choices per level).
* `qroot p m N := σ_N^{m·N!/N}`: `qroot^N = p^m` (`qroot_pow`), compatible under `N ∣ M`
  (`qroot_compat`: `qroot_M^{M/N} = qroot_N`), and AT LEVEL `m` it is the prescribed root
  `p` itself (`qroot_at`). In the application `p` is the ORIGINAL prescribed `2ℓ`-th root of the
  ORIGINAL Tate parameter and `m = 2ℓ`, so level one is `q` and level `2ℓ` is the original root.
* Roots of unity are NOT chosen: `K_N` adjoins the whole intrinsic group `μ_N(Ω)`
  (`levelSet`), so no primitive-root choice or cyclotomic twist enters.
* `Kfield N = K(μ_N(Ω), q_N)`, finite separable over `K`; `Kfield_mono` for `N ∣ M`.
* `Oring N = O_{K_N}`: the integral closure of `A` in `K_N`; Noetherian (`Oring.noetherian`).
* `levelHom`: the inclusions `O_{K_N} → O_{K_M}`, functorial (`levelHom_refl`, `levelHom_trans`).
* `qElt N ∈ O_{K_N}` with `levelHom (qElt N) = qElt M ^ (M/N)`; `levelIdeal N` the radical of
  `I·O_{K_N}` containing `qElt N`, preserved by the inclusions.
* `oneEquiv : A ≃+* O_{K_1}` sending the original `q = p^m` to `qElt 1` (level-one marking).
* `rootUnitDown`, `rootUnitUp`: the intrinsic `μ_M(O_{K_M}) → μ_N(O_{K_N})`, `ζ ↦ ζ^{M/N}`,
  and its surjectivity.
-/

noncomputable section

universe u

namespace Iut.SourceFaithful.GateASourceConstants

open Polynomial

/-! ### One coherent chain of roots in an algebraically closed field -/

section Roots

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- One coherent chain of roots: `σ_0 = p`, `σ_{k+1}^{k+1} = σ_k`. -/
def rootSeq (p : Ω) : ℕ → Ω
  | 0 => p
  | k + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (rootSeq p k) (Nat.succ_pos k))

theorem rootSeq_zero (p : Ω) : rootSeq p 0 = p := rfl

theorem rootSeq_succ (p : Ω) (k : ℕ) : rootSeq p (k + 1) ^ (k + 1) = rootSeq p k :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (rootSeq p k) (Nat.succ_pos k))

theorem rootSeq_add (p : Ω) (k j : ℕ) :
    ∃ e, (k + j).factorial = k.factorial * e ∧ rootSeq p (k + j) ^ e = rootSeq p k := by
  induction j with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨e, he, hr⟩ := ih
    refine ⟨e * (k + j + 1), ?_, ?_⟩
    · rw [← add_assoc, Nat.factorial_succ, he]; ring
    · rw [← add_assoc, mul_comm, pow_mul, rootSeq_succ, hr]

/-- `σ_M^{M!/N!} = σ_N` for `N ≤ M`. -/
theorem rootSeq_le (p : Ω) {N M : ℕ} (h : N ≤ M) :
    rootSeq p M ^ (M.factorial / N.factorial) = rootSeq p N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, he, hr⟩ := rootSeq_add p N j
  rw [he, Nat.mul_div_cancel_left _ (Nat.factorial_pos N), hr]

theorem rootSeq_factorial (p : Ω) (N : ℕ) : rootSeq p N ^ N.factorial = p := by
  have := rootSeq_le p (Nat.zero_le N)
  simpa [rootSeq] using this

/-- **The level-`N` root of `p^m`**, a power of the single chain `rootSeq p`. -/
def qroot (p : Ω) (m N : ℕ) : Ω := rootSeq p N ^ (m * N.factorial / N)

theorem qroot_pow (p : Ω) (m : ℕ) {N : ℕ} (hN : 0 < N) : qroot p m N ^ N = p ^ m := by
  rw [qroot, ← pow_mul, Nat.div_mul_cancel (Dvd.dvd.mul_left (Nat.dvd_factorial hN le_rfl) m),
    mul_comm, pow_mul, rootSeq_factorial]

/-- **Compatibility**: `qroot_M^{M/N} = qroot_N` for `N ∣ M`. -/
theorem qroot_compat (p : Ω) (m : ℕ) {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    qroot p m M ^ (M / N) = qroot p m N := by
  have hle : N ≤ M := Nat.le_of_dvd hM h
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := Nat.dvd_factorial hM le_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hN le_rfl
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hle
  have hcd : c * d = a * b := by
    have : N * (c * d) = N * (a * b) := by rw [← mul_assoc, ← hc, ← hd, hb]; ring
    exact Nat.eq_of_mul_eq_mul_left hN this
  rw [qroot, qroot, ← pow_mul, ← rootSeq_le p hle, ← pow_mul]
  congr 1
  rw [hd, Nat.mul_div_cancel_left _ (Nat.factorial_pos N), hc, Nat.mul_div_cancel_left _ hN,
    show m * (N * c * d) = N * a * (m * b) by rw [mul_assoc N, hcd]; ring,
    Nat.mul_div_cancel_left _ (by positivity), show m * (N * c) = N * (m * c) by ring,
    Nat.mul_div_cancel_left _ hN]
  nlinarith [hcd]

/-- **The prescribed root is retained**: at level `m` the system is `p` itself. -/
theorem qroot_at (p : Ω) {m : ℕ} (hm : 0 < m) : qroot p m m = p := by
  rw [qroot, Nat.mul_div_cancel_left _ hm, rootSeq_factorial]

/-- At level one the system is `p^m`. -/
theorem qroot_one (p : Ω) (m : ℕ) : qroot p m 1 = p ^ m := by
  simpa using qroot_pow p m Nat.one_pos

end Roots

/-! ### The fields `K_N = K(μ_N, q_N)` and their integers -/

section Fields

variable {A K Ω : Type u} [CommRing A] [Field K] [Algebra A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Generators of `K_N`: the level root `r N` and the WHOLE group `μ_N(Ω)`. -/
def levelSet (r : ℕ → Ω) (N : ℕ) : Set Ω := insert (r N) {x | x ^ N = 1}

variable (K) in
/-- **`K_N = K(μ_N, q_N)` inside the fixed algebraic closure.** -/
def Kfield (r : ℕ → Ω) (N : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (levelSet r N)

theorem root_mem_Kfield (r : ℕ → Ω) (N : ℕ) : r N ∈ Kfield K r N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

theorem rootUnit_mem_Kfield (r : ℕ → Ω) {N : ℕ} {x : Ω} (hx : x ^ N = 1) : x ∈ Kfield K r N :=
  IntermediateField.subset_adjoin _ _ (Or.inr hx)

theorem Kfield_mono (r : ℕ → Ω) {N M : ℕ} (h : N ∣ M) (hr : r M ^ (M / N) = r N) :
    Kfield K r N ≤ Kfield K r M := by
  rw [Kfield, IntermediateField.adjoin_le_iff]
  rintro x (rfl | hx)
  · rw [← hr]; exact pow_mem (root_mem_Kfield r M) _
  · apply rootUnit_mem_Kfield
    obtain ⟨a, rfl⟩ := h
    rw [pow_mul, show x ^ N = 1 from hx, one_pow]

instance Kfield.finiteDimensional [Algebra.IsAlgebraic K Ω] (r : ℕ → Ω) (N : ℕ) [NeZero N] :
    FiniteDimensional K (Kfield K r N) := by
  classical
  have : Finite (levelSet r N) := by
    apply Set.Finite.to_subtype
    apply Set.Finite.insert
    apply (Polynomial.nthRoots N (1 : Ω)).toFinset.finite_toSet.subset
    intro x hx
    simp only [Multiset.mem_toFinset, Finset.mem_coe]
    rw [Polynomial.mem_nthRoots (Nat.pos_of_neZero N)]; exact hx
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

variable (A K) in
/-- **`O_{K_N}`: the integral closure of `A` in `K_N`.** -/
abbrev Oring (r : ℕ → Ω) (N : ℕ) := integralClosure A (Kfield K r N)

instance Oring.noetherian [IsDomain A] [IsFractionRing A K] [Algebra.IsAlgebraic K Ω] [CharZero K] [IsIntegrallyClosed A]
    [IsNoetherianRing A] (r : ℕ → Ω) (N : ℕ) [NeZero N] : IsNoetherianRing (Oring A K r N) :=
  IsIntegralClosure.isNoetherianRing A K (Kfield K r N) (Oring A K r N)

/-! Generic lemmas for integral closures in intermediate fields `F ≤ G` of `Ω/K` (kept generic
so that no unfolding of the concrete `K_N` is ever needed). -/

/-- The value in `Ω` of an element of `O_F`. -/
abbrev val {F : IntermediateField K Ω} (x : integralClosure A F) : Ω := ((x : F) : Ω)

theorem val_injective {F : IntermediateField K Ω} :
    Function.Injective (val : integralClosure A F → Ω) := fun _ _ h => Subtype.ext (Subtype.ext h)

@[simp] theorem val_pow {F : IntermediateField K Ω} (x : integralClosure A F) (n : ℕ) :
    val (x ^ n) = val x ^ n := rfl

@[simp] theorem val_mul {F : IntermediateField K Ω} (x y : integralClosure A F) :
    val (x * y) = val x * val y := rfl

@[simp] theorem val_one {F : IntermediateField K Ω} : val (1 : integralClosure A F) = 1 := rfl

@[simp] theorem val_algebraMap {F : IntermediateField K Ω} (a : A) :
    val (algebraMap A (integralClosure A F) a) = algebraMap A Ω a := rfl

/-- An element of `F` whose value has a power in `A` is integral over `A`. -/
theorem isIntegral_of_pow {F : IntermediateField K Ω} (x : F) {n : ℕ} (hn : 0 < n) (a : A)
    (hx : (x : Ω) ^ n = algebraMap A Ω a) : IsIntegral A x := by
  refine IsIntegral.of_pow hn ?_
  have : x ^ n = algebraMap A F a := Subtype.ext hx
  rw [this]; exact isIntegral_algebraMap

/-- The element of `O_F` with a given value having a power in `A`. -/
def mkO (F : IntermediateField K Ω) (x : Ω) (hx : x ∈ F) {n : ℕ} (hn : 0 < n) (a : A)
    (hxa : x ^ n = algebraMap A Ω a) : integralClosure A F :=
  ⟨⟨x, hx⟩, isIntegral_of_pow ⟨x, hx⟩ hn a hxa⟩

@[simp] theorem val_mkO (F : IntermediateField K Ω) (x : Ω) (hx : x ∈ F) {n : ℕ} (hn : 0 < n)
    (a : A) (hxa : x ^ n = algebraMap A Ω a) : val (mkO (A := A) F x hx hn a hxa) = x := rfl

/-- **The inclusion `O_F → O_G`** induced by `F ≤ G`. -/
def incl {F G : IntermediateField K Ω} (hle : F ≤ G) :
    integralClosure A F →+* integralClosure A G where
  toFun x := ⟨⟨val x, hle (x : F).2⟩, by
    have := x.2.map ((IntermediateField.inclusion hle).restrictScalars A)
    exact this⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem val_incl {F G : IntermediateField K Ω} (hle : F ≤ G) (x : integralClosure A F) :
    val (incl hle x) = val x := rfl

theorem incl_ext {F G : IntermediateField K Ω} {f g : integralClosure A F →+* integralClosure A G}
    (h : ∀ x, val (f x) = val (g x)) : f = g :=
  RingHom.ext fun x => val_injective (h x)

theorem incl_refl {F : IntermediateField K Ω} (hle : F ≤ F) :
    incl (A := A) hle = RingHom.id _ := incl_ext fun _ => rfl

theorem incl_trans {F G H : IntermediateField K Ω} (h₁ : F ≤ G) (h₂ : G ≤ H) (h₃ : F ≤ H) :
    (incl (A := A) h₂).comp (incl h₁) = incl h₃ := incl_ext fun _ => rfl

theorem incl_algebraMap {F G : IntermediateField K Ω} (hle : F ≤ G) (a : A) :
    incl hle (algebraMap A (integralClosure A F) a) = algebraMap A (integralClosure A G) a := rfl

theorem incl_comp_algebraMap {F G : IntermediateField K Ω} (hle : F ≤ G) :
    (incl (A := A) hle).comp (algebraMap A (integralClosure A F)) =
      algebraMap A (integralClosure A G) := RingHom.ext (incl_algebraMap hle)

/-- The radical of `I·O_F`. -/
def radIdeal (I : Ideal A) (F : IntermediateField K Ω) : Ideal (integralClosure A F) :=
  (I.map (algebraMap A (integralClosure A F))).radical

theorem radIdeal_map_le (I : Ideal A) {F G : IntermediateField K Ω} (hle : F ≤ G) :
    (radIdeal I F).map (incl (A := A) hle) ≤ radIdeal I G := by
  refine (Ideal.map_radical_le _).trans (Ideal.radical_mono ?_)
  rw [Ideal.map_map, incl_comp_algebraMap]

theorem le_radIdeal (I : Ideal A) (F : IntermediateField K Ω) :
    I.map (algebraMap A (integralClosure A F)) ≤ radIdeal I F := Ideal.le_radical

/-- **The level inclusion `O_{K_N} → O_{K_M}`.** -/
abbrev levelHom {r : ℕ → Ω} {N M : ℕ} (hle : Kfield K r N ≤ Kfield K r M) :
    Oring A K r N →+* Oring A K r M := incl hle

/-- The level ideal: the radical of `I·O_{K_N}`. -/
abbrev levelIdeal (I : Ideal A) (r : ℕ → Ω) (N : ℕ) : Ideal (Oring A K r N) :=
  radIdeal I (Kfield K r N)

end Fields

/-! ### The compatible system of roots of the original `q = p^m` -/

section Tower

variable {A K Ω : Type u} [CommRing A] [Field K] [Algebra A K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (p : A) (m : ℕ)

/-- The compatible system `N ↦ (p^m)^{1/N}` in `Ω`, equal to `p` at level `m`. -/
abbrev rts (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] : ℕ → Ω :=
  qroot (algebraMap A Ω p) m

omit [Algebra A K] [IsScalarTower A K Ω] in
theorem Kfield_le {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    Kfield K (rts p m Ω) N ≤ Kfield K (rts p m Ω) M :=
  Kfield_mono _ h (qroot_compat _ m hN h hM)

variable (K) in
/-- **The level node parameter `q_N = q^{1/N} ∈ O_{K_N}`.** -/
def qElt {N : ℕ} (hN : 0 < N) : Oring A K (rts p m Ω) N :=
  mkO _ (rts p m Ω N) (root_mem_Kfield _ N) hN (p ^ m) (by
    rw [rts, qroot_pow _ m hN, map_pow])

theorem val_qElt {N : ℕ} (hN : 0 < N) : val (qElt K p m hN) = rts p m Ω N := rfl

theorem qElt_pow {N : ℕ} (hN : 0 < N) :
    qElt K p m hN ^ N = algebraMap A (Oring A K (rts p m Ω) N) (p ^ m) :=
  val_injective (by rw [val_pow, val_qElt, val_algebraMap, qroot_pow _ m hN, map_pow])

theorem levelHom_qElt {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    levelHom (Kfield_le (K := K) (Ω := Ω) p m hN h hM) (qElt K p m hN) =
      qElt K p m hM ^ (M / N) :=
  val_injective (by rw [val_incl, val_pow, val_qElt, val_qElt, qroot_compat _ m hN h hM])

/-- At level `m` the node parameter is the ORIGINAL prescribed root `p`. -/
theorem qElt_at (hm : 0 < m) :
    qElt K p m hm = algebraMap A (Oring A K (rts p m Ω) m) p :=
  val_injective (by rw [val_qElt, val_algebraMap, rts, qroot_at _ hm])

theorem qElt_mem (I : Ideal A) (hp : p ^ m ∈ I) {N : ℕ} (hN : 0 < N) :
    qElt K p m hN ∈ levelIdeal (Ω := Ω) I (rts p m Ω) N :=
  ⟨N, by rw [qElt_pow]; exact Ideal.mem_map_of_mem _ hp⟩

/-! ### Level one is the original base -/

theorem Kfield_one_eq_bot : Kfield K (rts p m Ω) 1 = ⊥ := by
  rw [Kfield, IntermediateField.adjoin_eq_bot_iff]
  rintro x (rfl | hx)
  · rw [rts, qroot_one, ← map_pow, IsScalarTower.algebraMap_apply A K Ω]
    exact IntermediateField.algebraMap_mem _ _
  · have : x = 1 := by simpa using hx
    rw [this]; exact one_mem _

variable [IsFractionRing A K] [IsIntegrallyClosed A]

theorem algebraMap_one_bijective :
    Function.Bijective (algebraMap A (Oring A K (rts p m Ω) 1)) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' := congrArg val h
    rw [val_algebraMap, val_algebraMap, IsScalarTower.algebraMap_apply A K Ω,
      IsScalarTower.algebraMap_apply A K Ω] at h'
    exact IsFractionRing.injective A K ((algebraMap K Ω).injective h')
  · have hmem : val x ∈ (⊥ : IntermediateField K Ω) := by
      rw [← Kfield_one_eq_bot (A := A) p m]; exact (x : Kfield K (rts p m Ω) 1).2
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hmem
    have hval : IsIntegral A (val x) :=
      x.2.map ((Kfield K (rts p m Ω) 1).val.restrictScalars A)
    have hint : IsIntegral A k := by
      rw [← hk] at hval
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K Ω)
        (algebraMap K Ω).injective).mp hval
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨a, val_injective ?_⟩
    rw [val_algebraMap, ← hk, ← IsScalarTower.algebraMap_apply]

/-- **Level-one marking**: `A ≃ O_{K_1}`, the original base. -/
def oneEquiv : A ≃+* Oring A K (rts p m Ω) 1 :=
  RingEquiv.ofBijective _ (algebraMap_one_bijective p m)

theorem oneEquiv_apply (a : A) :
    oneEquiv (K := K) (Ω := Ω) p m a = algebraMap A _ a := rfl

/-- Under the level-one marking the original `q = p^m` is the level-one node parameter. -/
theorem oneEquiv_q : oneEquiv (K := K) (Ω := Ω) p m (p ^ m) = qElt K p m Nat.one_pos := by
  rw [oneEquiv_apply, ← qElt_pow, pow_one]

end Tower

/-! ### The intrinsic cyclotomic groups `μ_N(O_{K_N})` and the maps `ζ ↦ ζ^{M/N}` -/

section Units

variable {A K Ω : Type u} [CommRing A] [Field K] [Algebra A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  {r : ℕ → Ω}

/-- An `N`-th root of unity of `Ω` as an element of `O_{K_N}` (no choice involved). -/
def unitO (r : ℕ → Ω) {N : ℕ} (hN : 0 < N) (x : Ω) (hx : x ^ N = 1) : Oring A K r N :=
  mkO _ x (rootUnit_mem_Kfield r hx) hN 1 (by rw [hx, map_one])

/-- **Descent `μ_M → μ_N`, `ζ' ↦ ζ'^{M/N}`**, landing in `O_{K_N}`. -/
def rootUnitDown {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (ζ' : Oring A K r M)
    (hζ' : ζ' ^ M = 1) : Oring A K r N :=
  unitO r hN (val ζ' ^ (M / N)) (by
    rw [← pow_mul, Nat.div_mul_cancel h, ← val_pow, hζ', val_one])

theorem rootUnitDown_pow {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (ζ' : Oring A K r M)
    (hζ' : ζ' ^ M = 1) : rootUnitDown (A := A) (K := K) hN h ζ' hζ' ^ N = 1 :=
  val_injective (by
    rw [val_pow, rootUnitDown, unitO, val_mkO, ← pow_mul, Nat.div_mul_cancel h, ← val_pow, hζ']
    rfl)

theorem levelHom_rootUnitDown {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (ζ' : Oring A K r M)
    (hζ' : ζ' ^ M = 1) (hle : Kfield K r N ≤ Kfield K r M) :
    levelHom hle (rootUnitDown hN h ζ' hζ') = ζ' ^ (M / N) :=
  val_injective (by rw [val_incl, val_pow]; rfl)

/-- **Surjectivity of `μ_M(O_{K_M}) → μ_N(O_{K_N})`.** -/
theorem rootUnitDown_surjective [IsAlgClosed Ω] {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M)
    (hle : Kfield K r N ≤ Kfield K r M) (ζ : Oring A K r N) (hζ : ζ ^ N = 1) :
    ∃ ζ' : Oring A K r M, ζ' ^ M = 1 ∧ ζ' ^ (M / N) = levelHom hle ζ := by
  have hk : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM h) hN
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (val ζ) hk
  have hyM : y ^ M = 1 := by
    rw [← Nat.div_mul_cancel h, pow_mul, hy, ← val_pow, hζ, val_one]
  refine ⟨unitO r hM y hyM, val_injective ?_, val_injective ?_⟩
  · rw [val_pow, unitO, val_mkO, hyM, val_one]
  · rw [val_pow, unitO, val_mkO, hy, val_incl]

end Units

/-! ### Adic completeness of `O_{K_N}` for the level ideal -/

section Adic

theorem smodEq_ideal_iff {R : Type*} [CommRing R] (J : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (J ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

/-- Adic completeness only depends on the adic topology: `J ≤ J'` with `J'^k ≤ J`. -/
theorem isAdicComplete_of_pow_le {R : Type*} [CommRing R] {J J' : Ideal R} (hle : J ≤ J')
    {k : ℕ} (hk : J' ^ k ≤ J) [h : IsAdicComplete J R] : IsAdicComplete J' R := by
  set k₁ := max k 1
  have hk₁ : 1 ≤ k₁ := le_max_right _ _
  have hk' : J' ^ k₁ ≤ J := (Ideal.pow_le_pow_right (le_max_left _ _)).trans hk
  have hpow' : ∀ n, J' ^ (k₁ * n) ≤ J ^ n := fun n => by
    rw [pow_mul]; exact Ideal.pow_right_mono hk' n
  have H : IsHausdorff J' R := ⟨fun x hx => h.toIsHausdorff.haus x fun n => by
    have := hx (k₁ * n)
    rw [smodEq_ideal_iff] at this ⊢
    exact hpow' n this⟩
  have P : IsPrecomplete J' R := ⟨fun f hf => by
    obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec (f := fun n => f (k₁ * n)) (fun {m n} hmn => by
      have := hf (Nat.mul_le_mul_left k₁ hmn)
      rw [smodEq_ideal_iff] at this ⊢
      exact hpow' m this)
    refine ⟨L, fun n => ?_⟩
    have h1 := hf (show n ≤ k₁ * n from Nat.le_mul_of_pos_left n hk₁)
    have h2 := hL n
    rw [smodEq_ideal_iff] at h1 h2 ⊢
    have h2' : f (k₁ * n) - L ∈ J' ^ n := Ideal.pow_right_mono hle n h2
    have := Ideal.add_mem _ h1 h2'
    simpa using this⟩
  exact {}

/-- A finite module over an `I`-adically complete Noetherian ring is `I`-adically complete. -/
theorem isAdicComplete_finite {R M : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  let e := AdicCompletion.ofLinearEquiv I R
  have heq : ⇑(AdicCompletion.of I M) = ⇑(AdicCompletion.ofTensorProduct I M) ∘
      ⇑(LinearEquiv.rTensor M e) ∘ ⇑(TensorProduct.lid R M).symm := by
    ext x
    simp only [Function.comp_apply, TensorProduct.lid_symm_apply, LinearEquiv.rTensor_tmul,
      AdicCompletion.ofTensorProduct_tmul, e, AdicCompletion.ofLinearEquiv_apply]
    rw [show AdicCompletion.of I R 1 = 1 from rfl, one_smul]
  rw [heq]
  exact (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M).comp
    ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))

variable {A K Ω : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [Algebra.IsAlgebraic K Ω]
  [CharZero K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **`O_{K_N}` is complete for its level ideal** `rad(I·O_{K_N})`, when `A` is `I`-adically
complete. -/
theorem Oring_isAdicComplete (I : Ideal A) [IsAdicComplete I A] (r : ℕ → Ω) (N : ℕ) [NeZero N] :
    IsAdicComplete (levelIdeal (K := K) I r N) (Oring A K r N) := by
  haveI : Module.Finite A (Oring A K r N) :=
    IsIntegralClosure.finite A K (Kfield K r N) (Oring A K r N)
  haveI : IsAdicComplete I (Oring A K r N) := isAdicComplete_finite I
  haveI : IsAdicComplete (I.map (algebraMap A (Oring A K r N))) (Oring A K r N) :=
    (IsAdicComplete.map_algebraMap_iff I (Oring A K r N)).mpr inferInstance
  obtain ⟨k, hk⟩ := Ideal.exists_radical_pow_le_of_fg (I.map (algebraMap A (Oring A K r N)))
    (IsNoetherian.noetherian _)
  exact isAdicComplete_of_pow_le (J := I.map (algebraMap A (Oring A K r N))) Ideal.le_radical hk

end Adic

end Iut.SourceFaithful.GateASourceConstants
