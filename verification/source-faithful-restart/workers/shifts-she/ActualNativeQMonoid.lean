import ActualGaloisUnits
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The actual local q-monoid, its full unit factor, and genuine Galois action

Source: IUT III, Remark 3.9.4(iv), p124, uses the ACTUAL multiplicative
submonoid `O_k^x * q^N` inside the local field; Remark 3.9.5(Ob7), pp135--137,
requires retaining its unit and local-Galois portions. Here the field is the
actual fixed algebraic closure `PadicAlgCl p`, with its genuine spectral norm.
The full norm-one units are the already constructed `ActualGaloisUnits`.

`qMonoid` is an actual submonoid of the closure's multiplicative group. Its
explicit product decomposition retains every unit, not only a scalar degree.
The distinguished generator is the chosen actual field element q. Galois
automorphisms generally change q by a unit: this twist is constructed and
its cocycle identity is proved. No false pointwise Galois invariance of q is
assumed. The induced exponent/marking modulo units is nevertheless retained.

The source's q is UNDERLINED q_v (a selected 2*l-th root of the ordinary Tate
parameter). This module takes that genuine chosen root as q; it introduces
no claim about a missing root or the subsequent normalization weights.

Scope: local native monoid and its actual unit/Galois data. Powers of a Galois
automorphism in this file are NOT log-links. No all-integer log-shift diagram,
global BPS, cQ3 marking, SHE, or Corollary3.12 is asserted from these results.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualNativeQMonoid

open ActualGaloisUnits

variable (p : ℕ) [Fact p.Prime]
variable (q : (PadicAlgCl p)ˣ)

/-- The actual source local monoid, retaining its full unit factor. -/
def qMonoid : Submonoid (PadicAlgCl p)ˣ where
  carrier := {x | ∃ n : ℕ, ∃ u : UnitsBar p, x = u.1 * q ^ n}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, u, rfl⟩ ⟨n, v, rfl⟩
    refine ⟨m + n, u * v, ?_⟩
    change u.1 * q ^ m * (v.1 * q ^ n) = (u.1 * v.1) * q ^ (m + n)
    rw [pow_add]
    ac_rfl

theorem q_norm_pos : 0 < ‖(q : PadicAlgCl p)‖ := norm_pos_iff.mpr q.ne_zero

theorem decomposition_norm (n : ℕ) (u : UnitsBar p) :
    ‖((u.1 * q ^ n : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ =
      ‖(q : PadicAlgCl p)‖ ^ n := by
  have hu : ‖((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1 := u.2
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hu, one_mul]

/-- Membership is a property of actual field units, with explicit unit factors.
This criterion constructs the factor rather than replacing the monoid by N. -/
theorem mem_qMonoid_iff_norm (x : (PadicAlgCl p)ˣ) :
    x ∈ qMonoid p q ↔ ∃ n : ℕ, ‖(x : PadicAlgCl p)‖ = ‖(q : PadicAlgCl p)‖ ^ n := by
  constructor
  · rintro ⟨n, u, rfl⟩
    exact ⟨n, decomposition_norm p q n u⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ⟨x / q ^ n, ?_⟩, ?_⟩
    · change ‖((x / q ^ n : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1
      rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        norm_div, norm_pow, hn, div_self (pow_pos (q_norm_pos p q) n).ne']
    · exact (div_mul_cancel x (q ^ n)).symm

variable (hq : ‖(q : PadicAlgCl p)‖ < 1)

include hq in
/-- The actual nonunit q makes its exponent unique modulo the full unit group. -/
theorem exponent_unique {n m : ℕ} {u v : UnitsBar p}
    (h : u.1 * q ^ n = v.1 * q ^ m) : n = m := by
  apply (pow_right_strictAnti₀ (q_norm_pos p q) hq).injective
  have hn := congrArg (fun x : (PadicAlgCl p)ˣ => ‖(x : PadicAlgCl p)‖) h
  rw [decomposition_norm p q n u, decomposition_norm p q m v] at hn
  exact hn

/-- The explicit native splitting map. It retains both factors. -/
def splitMap : UnitsBar p × Multiplicative ℕ →* qMonoid p q where
  toFun x := ⟨x.1.1 * q ^ x.2.toAdd, ⟨x.2.toAdd, x.1, rfl⟩⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change x.1.1 * y.1.1 * q ^ (x.2.toAdd + y.2.toAdd) =
      (x.1.1 * q ^ x.2.toAdd) * (y.1.1 * q ^ y.2.toAdd)
    rw [pow_add]
    ac_rfl

include hq in
theorem splitMap_bijective : Function.Bijective (splitMap p q) := by
  constructor
  · rintro ⟨u, n⟩ ⟨v, m⟩ h
    have hv : u.1 * q ^ n.toAdd = v.1 * q ^ m.toAdd := congrArg Subtype.val h
    have he : n.toAdd = m.toAdd := exponent_unique p q hq hv
    have hnm : n = m := congrArg Multiplicative.ofAdd he
    subst m
    have huv : u = v := Subtype.ext (mul_right_cancel hv)
    exact Prod.ext huv rfl
  · rintro ⟨x, n, u, hx⟩
    exact ⟨(u, Multiplicative.ofAdd n), Subtype.ext hx.symm⟩

/-- The source's local product decomposition, on the actual closure monoid. -/
def splitEquiv : UnitsBar p × Multiplicative ℕ ≃* qMonoid p q :=
  MulEquiv.ofBijective (splitMap p q) (splitMap_bijective p q hq)

/-- Native exponent of an actual q-monoid element. -/
def exponent (x : qMonoid p q) : ℕ := ((splitEquiv p q hq).symm x).2.toAdd

@[simp] theorem exponent_split (u : UnitsBar p) (n : ℕ) :
    exponent p q hq (splitMap p q (u, Multiplicative.ofAdd n)) = n := by
  exact congrArg (fun z : UnitsBar p × Multiplicative ℕ => z.2.toAdd)
    ((splitEquiv p q hq).symm_apply_apply (u, Multiplicative.ofAdd n))

theorem norm_exponent (x : qMonoid p q) :
    ‖((x : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ =
      ‖(q : PadicAlgCl p)‖ ^ exponent p q hq x := by
  obtain ⟨⟨u, n⟩, rfl⟩ := (splitMap_bijective p q hq).2 x
  have he : exponent p q hq (splitMap p q (u, n)) = n.toAdd :=
    congrArg (fun z : UnitsBar p × Multiplicative ℕ => z.2.toAdd)
      ((splitEquiv p q hq).symm_apply_apply (u, n))
  rw [he]
  exact decomposition_norm p q n.toAdd u

theorem exponent_eq_of_norm_eq {x y : qMonoid p q}
    (h : ‖((x : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ =
      ‖((y : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖) :
    exponent p q hq x = exponent p q hq y := by
  apply (pow_right_strictAnti₀ (q_norm_pos p q) hq).injective
  rw [norm_exponent p q hq x, norm_exponent p q hq y] at h
  exact h

/-- The distinguished ACTUAL q-generator, not an anonymous degree element. -/
def pilotGenerator : qMonoid p q := splitMap p q (1, Multiplicative.ofAdd 1)

@[simp] theorem pilotGenerator_val : (pilotGenerator p q : (PadicAlgCl p)ˣ) = q := by
  simp [pilotGenerator, splitMap]

@[simp] theorem exponent_pilotGenerator : exponent p q hq (pilotGenerator p q) = 1 :=
  exponent_split p q hq 1 1

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The genuine field-Galois action on all ambient multiplicative units. -/
def ambientGalois (σ : GK p K) : (PadicAlgCl p)ˣ ≃* (PadicAlgCl p)ˣ :=
  Units.mapEquiv σ.toRingEquiv.toMulEquiv

@[simp] theorem ambientGalois_val (σ : GK p K) (x : (PadicAlgCl p)ˣ) :
    ((ambientGalois p K σ x : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      σ (x : PadicAlgCl p) := rfl

/-- Galois generally moves q by an actual norm-one unit; retain that twist. -/
def galoisTwist (σ : GK p K) : UnitsBar p :=
  ⟨ambientGalois p K σ q / q, by
    change ‖((ambientGalois p K σ q / q : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1
    rw [Units.val_div_eq_div_val, ambientGalois_val, norm_div,
      norm_galois K, div_self (q_norm_pos p q).ne']⟩

theorem galois_q (σ : GK p K) :
    ambientGalois p K σ q = (galoisTwist p q K σ).1 * q := by
  change ambientGalois p K σ q = (ambientGalois p K σ q / q) * q
  rw [div_mul_cancel]

/-- The full local q-monoid is genuinely Galois stable. -/
theorem galois_mem (σ : GK p K) {x : (PadicAlgCl p)ˣ}
    (hx : x ∈ qMonoid p q) : ambientGalois p K σ x ∈ qMonoid p q := by
  obtain ⟨n, hn⟩ := (mem_qMonoid_iff_norm p q x).mp hx
  apply (mem_qMonoid_iff_norm p q _).mpr
  exact ⟨n, by rw [ambientGalois_val, norm_galois K, hn]⟩

/-- Restriction of the genuine Galois automorphism to the actual q-monoid. -/
def galoisMap (σ : GK p K) : qMonoid p q →* qMonoid p q where
  toFun x := ⟨ambientGalois p K σ x.1, galois_mem p q K σ x.2⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' x y := by apply Subtype.ext; exact map_mul _ x.1 y.1

/-- The induced marking modulo the full units is preserved, while q itself
may move. This retains the actual local Galois action, not a trivial action. -/
theorem exponent_galois (σ : GK p K) (x : qMonoid p q) :
    exponent p q hq (galoisMap p q K σ x) = exponent p q hq x := by
  apply exponent_eq_of_norm_eq p q hq
  exact norm_galois K σ _

/-- Every INTEGER iterate of the genuine Galois automorphism preserves the
native q marking. These iterates are not being called log-links. -/
theorem exponent_galois_zpow (σ : GK p K) (m : ℤ) (x : qMonoid p q) :
    exponent p q hq (galoisMap p q K (σ ^ m) x) = exponent p q hq x :=
  exponent_galois p q hq K (σ ^ m) x

/-- The genuine Galois action remains an action on the entire monoid,
including its nontrivial full unit factor. -/
instance qGaloisAction : MulDistribMulAction (GK p K) (qMonoid p q) where
  smul σ x := galoisMap p q K σ x
  one_smul x := by apply Subtype.ext; apply Units.ext; rfl
  mul_smul σ τ x := by apply Subtype.ext; apply Units.ext; rfl
  smul_one σ := (galoisMap p q K σ).map_one
  smul_mul σ x y := (galoisMap p q K σ).map_mul x y

/-- The actual q-unit twist is a cocycle, so repeated Galois operations
retain the same chosen q normalization rather than choosing fresh twists. -/
theorem galoisTwist_cocycle (σ τ : GK p K) :
    galoisTwist p q K (σ * τ) =
      (σ • galoisTwist p q K τ) * galoisTwist p q K σ := by
  apply Subtype.ext
  change ambientGalois p K σ (ambientGalois p K τ q) / q =
    ambientGalois p K σ (ambientGalois p K τ q / q) *
      (ambientGalois p K σ q / q)
  rw [map_div]
  rw [div_mul_div_cancel]

/-- A native unit acts on the actual monoid by multiplication. This action
is retained, rather than silently quotienting the monoid to its exponent. -/
def unitShift (u : UnitsBar p) (x : qMonoid p q) : qMonoid p q :=
  ⟨u.1 * x.1, by
    obtain ⟨n, v, hv⟩ := x.2
    refine ⟨n, u * v, ?_⟩
    change u.1 * x.1 = (u.1 * v.1) * q ^ n
    rw [hv, mul_assoc]⟩

/-- Native unit and full-root-of-unity ambiguities preserve the q marking. -/
theorem exponent_unitShift (u : UnitsBar p) (x : qMonoid p q) :
    exponent p q hq (unitShift p q u x) = exponent p q hq x := by
  apply exponent_eq_of_norm_eq p q hq
  change ‖((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p) *
    ((x.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = _
  have hu : ‖((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1 := u.2
  rw [norm_mul, hu, one_mul]

/-- Galois conjugates unit changes coherently on the full marked monoid. -/
theorem galois_unitShift (σ : GK p K) (u : UnitsBar p) (x : qMonoid p q) :
    galoisMap p q K σ (unitShift p q u x) =
      unitShift p q (σ • u) (galoisMap p q K σ x) := by
  apply Subtype.ext
  apply Units.ext
  exact map_mul σ _ _

/-- Each actual Galois automorphism acts continuously in the native norm
topology. This is not a claim about joint continuity of an unbuilt ind-action. -/
theorem ambientGalois_continuous (σ : GK p K) :
    Continuous (ambientGalois p K σ) := by
  have hi : Isometry (σ : PadicAlgCl p → PadicAlgCl p) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm, ← map_sub, norm_galois K]
  exact Units.continuous_map hi.continuous

theorem galoisMap_continuous (σ : GK p K) : Continuous (galoisMap p q K σ) :=
  ((ambientGalois_continuous p K σ).comp continuous_subtype_val).subtype_mk _

/-- The actual selected q-root normalization over the fixed local base
forces its Galois twist to be a root of unity of that SAME order. -/
theorem galoisTwist_pow_eq_one (N : ℕ) (Q : Kˣ)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K))
    (σ : GK p K) : galoisTwist p q K σ ^ N = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (((ambientGalois p K σ q / q) ^ N : (PadicAlgCl p)ˣ) : PadicAlgCl p) = 1
  rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, ambientGalois_val,
    div_pow, ← map_pow, hroot, σ.commutes]
  rw [← hroot, div_self (pow_ne_zero _ q.ne_zero)]

/-- Full roots-of-unity ambiguity is retained as the actual torsion subgroup,
not replaced by a selected finite quotient or a trivial Galois action. -/
theorem galoisTwist_mem_torsion (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K))
    (σ : GK p K) : galoisTwist p q K σ ∈ CommGroup.torsion (UnitsBar p) := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  exact ⟨N, hN, galoisTwist_pow_eq_one p q K N Q hroot σ⟩

/-- In particular every integer Galois iterate respects the SAME chosen
q-root marking up to the prescribed roots of unity. Negative iterates are
included, without identifying Galois iterates with log-link shifts. -/
theorem galois_q_zpow_up_to_torsion (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K))
    (σ : GK p K) (m : ℤ) :
    ∃ ζ : UnitsBar p, ζ ∈ CommGroup.torsion (UnitsBar p) ∧ ζ ^ N = 1 ∧
      ambientGalois p K (σ ^ m) q = ζ.1 * q :=
  ⟨galoisTwist p q K (σ ^ m),
    galoisTwist_mem_torsion p q K N hN Q hroot (σ ^ m),
    galoisTwist_pow_eq_one p q K N Q hroot (σ ^ m),
    galois_q p q K (σ ^ m)⟩

/-- In the native product decomposition, the true Galois action includes
the constructed q-unit cocycle. The unit factor is not made trivial. -/
theorem galois_split (σ : GK p K) (u : UnitsBar p) (n : ℕ) :
    galoisMap p q K σ (splitMap p q (u, Multiplicative.ofAdd n)) =
      splitMap p q ((σ • u) * galoisTwist p q K σ ^ n,
        Multiplicative.ofAdd n) := by
  apply Subtype.ext
  change ambientGalois p K σ (u.1 * q ^ n) =
    ((σ • u).1 * (galoisTwist p q K σ).1 ^ n) * q ^ n
  rw [map_mul, map_pow, galois_q p q K σ, mul_pow]
  have hu : ambientGalois p K σ u.1 = (σ • u).1 := rfl
  rw [hu]
  ac_rfl

/-- The genuine ambient field-unit quotient by ALL roots of unity. -/
abbrev AmbientMuQuotient :=
  (PadicAlgCl p)ˣ ⧸ CommGroup.torsion (PadicAlgCl p)ˣ

def ambientMuMap : (PadicAlgCl p)ˣ →* AmbientMuQuotient p :=
  QuotientGroup.mk' _

/-- Restriction of the actual ambient roots-of-unity quotient to the
actual q-monoid; the chosen generator remains its actual field class. -/
def qMuMap : qMonoid p q →* AmbientMuQuotient p :=
  (ambientMuMap p).comp (qMonoid p q).subtype

@[simp] theorem qMuMap_pilotGenerator :
    qMuMap p q (pilotGenerator p q) = ambientMuMap p q := by
  simp [qMuMap, pilotGenerator_val]

/-- Genuine field-Galois action on the whole ambient mu-quotient. -/
def ambientMuGalois (σ : GK p K) : AmbientMuQuotient p →* AmbientMuQuotient p :=
  QuotientGroup.map _ _ (ambientGalois p K σ).toMonoidHom
    (CommGroup.le_comap_torsion _)

@[simp] theorem ambientMuGalois_mk (σ : GK p K) (x : (PadicAlgCl p)ˣ) :
    ambientMuGalois p K σ (ambientMuMap p x) =
      ambientMuMap p (ambientGalois p K σ x) := rfl

/-- The whole ambient mu-quotient retains the genuine group action,
including its unit part; fixing the pilot below does not trivialize it. -/
instance ambientMuAction : MulDistribMulAction (GK p K) (AmbientMuQuotient p) where
  smul σ x := ambientMuGalois p K σ x
  one_smul x := by
    induction x using QuotientGroup.induction_on with
    | H u =>
      change ambientMuMap p (ambientGalois p K 1 u) = ambientMuMap p u
      congr 1
  mul_smul σ τ x := by
    induction x using QuotientGroup.induction_on with
    | H u =>
      change ambientMuMap p (ambientGalois p K (σ * τ) u) =
        ambientMuMap p (ambientGalois p K σ (ambientGalois p K τ u))
      congr 1
  smul_one σ := (ambientMuGalois p K σ).map_one
  smul_mul σ x y := (ambientMuGalois p K σ).map_mul x y

/-- The local q marking commutes with the actual Galois/quotient diagram. -/
theorem qMuMap_galois (σ : GK p K) (x : qMonoid p q) :
    qMuMap p q (galoisMap p q K σ x) =
      ambientMuGalois p K σ (qMuMap p q x) := rfl

/-- Under the actual selected q-root normalization, the chosen pilot class
is Galois-fixed in the ambient field-unit mu-quotient. The full unit action
elsewhere is retained; only this distinguished class is being fixed. -/
theorem native_pilot_mu_fixed (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K))
    (σ : GK p K) :
    ambientMuGalois p K σ (qMuMap p q (pilotGenerator p q)) =
      qMuMap p q (pilotGenerator p q) := by
  rw [qMuMap_pilotGenerator, ambientMuGalois_mk]
  apply QuotientGroup.eq_iff_div_mem.mpr
  have hζ := galoisTwist_mem_torsion p q K N hN Q hroot σ
  exact CommGroup.le_comap_torsion (unitSubgroup p).subtype hζ

/-- Negative as well as positive Galois iterates retain the SAME chosen
native q class; no iterate of a log-link is silently substituted here. -/
theorem native_pilot_mu_fixed_zpow (N : ℕ) (hN : 0 < N) (Q : Kˣ)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K))
    (σ : GK p K) (m : ℤ) :
    ambientMuGalois p K (σ ^ m) (qMuMap p q (pilotGenerator p q)) =
      qMuMap p q (pilotGenerator p q) :=
  native_pilot_mu_fixed p q K N hN Q hroot (σ ^ m)

/-- The required selected root exists in the ACTUAL algebraic closure;
its existence is not postulated as a missing comparison statement. -/
theorem exists_native_pilot_root (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    ∃ r : (PadicAlgCl p)ˣ,
      (r : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K) := by
  obtain ⟨r, hr⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (PadicAlgCl p) (Q : K)) hN
  have hQ : algebraMap K (PadicAlgCl p) (Q : K) ≠ 0 :=
    (algebraMap K (PadicAlgCl p)).injective.ne Q.ne_zero
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow hN.ne'] at hr
    exact hQ hr.symm
  exact ⟨Units.mk0 r hr0, hr⟩

/-- One genuine chosen normalized root; its ambiguity is handled by the
root-of-unity and Galois statements above. For the source take N=2*l. -/
def chosenNativePilotRoot (N : ℕ) (hN : 0 < N) (Q : Kˣ) : (PadicAlgCl p)ˣ :=
  Classical.choose (exists_native_pilot_root p K N hN Q)

theorem chosenNativePilotRoot_spec (N : ℕ) (hN : 0 < N) (Q : Kˣ) :
    (chosenNativePilotRoot p K N hN Q : PadicAlgCl p) ^ N =
      algebraMap K (PadicAlgCl p) (Q : K) :=
  Classical.choose_spec (exists_native_pilot_root p K N hN Q)

/-- A normalized root of an actual Tate parameter of norm<1 is itself a
nonunit, so the native product decomposition has a unique exponent. -/
theorem native_root_norm_lt_one (N : ℕ) (Q : Kˣ)
    (hQ : ‖(Q : K)‖ < 1)
    (hroot : (q : PadicAlgCl p) ^ N = algebraMap K (PadicAlgCl p) (Q : K)) :
    ‖(q : PadicAlgCl p)‖ < 1 := by
  have hpow : ‖(q : PadicAlgCl p)‖ ^ N < 1 := by
    rw [← norm_pow, hroot]
    exact hQ
  by_contra hq
  have hle : 1 ≤ ‖(q : PadicAlgCl p)‖ := le_of_not_gt hq
  exact (not_lt_of_ge (one_le_pow₀ hle)) hpow

/-- Different ACTUAL choices of the same normalized root yield precisely
the same native ambient mu class. No stronger equality of field roots is used. -/
theorem normalized_root_mu_eq (N : ℕ) (hN : 0 < N) (r s : (PadicAlgCl p)ˣ)
    (hroot : (r : PadicAlgCl p) ^ N = (s : PadicAlgCl p) ^ N) :
    ambientMuMap p r = ambientMuMap p s := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨N, hN, ?_⟩
  apply Units.ext
  change (((r / s) ^ N : (PadicAlgCl p)ˣ) : PadicAlgCl p) = 1
  rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
    div_pow, hroot, div_self (pow_ne_zero _ s.ne_zero)]

/-- The entire actual local q-monoid lies in the native closed unit ball.
This is boundedness, not a claim of compactness of the algebraic closure. -/
theorem norm_qMonoid_le_one (hq : ‖(q : PadicAlgCl p)‖ < 1) (x : qMonoid p q) :
    ‖((x : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ ≤ 1 := by
  rw [norm_exponent p q hq x]
  exact pow_le_one₀ (norm_nonneg _) hq.le

end Iut.SourceFaithful.ActualNativeQMonoid
