import FaltingsZetaCorollary
import RequestProject.Faltings.Calculus.IrreducibleDivisorPoleReverse

/-! # M21e, row Z16: the flat/vertical factorization and infinitely many irreducible divisors

Faltings 1984, §8, p.423 [p✓]:

> The corollary shows that there are infinitely many irreducible divisors of degree `d ≥ 2g`, if
> there exist any such divisors at all. More precisely, we have the obvious formula
> `ζ(L, d, s) = ζ(L, 0, s) · Σ_{deg D = d, D flat over B} exp(−s⟨L, D⟩)`, so that the sum
> `Σ_{D irreducible, flat/B} exp(−s⟨L, D⟩) = ζ̃(L, d, s)` has a singularity at
> `s = (d + 1 − g)/r` for `d ≥ 2g`.

## Proved here, on the actual surface

* **The factorization** `faltingsZetaFlatVerticalEquiv`: the effective classes of degree `n`
  (modulo the (−2)-curves) are in bijection with pairs (an effective *flat* finite divisor `H` of
  degree `n`, an effective *vertical* class). The flat part of a representative does not depend on
  the representative because the (−2)-lattice is vertical. Heights add
  (`faltingsZetaFlatVerticalEquiv_height`).
* `faltingsZeta_flat_vertical_factorization`: `ζ_ℝ(L, n, s) = Z_vert(s) · Z_flat(n, s)` wherever
  `ζ_ℝ(L, n, s)` converges and its index set is nonempty. Here `Z_vert` is the series over the
  effective vertical classes; it is the paper's `ζ(L, 0, s)` (an effective divisor of degree `0` is
  vertical once horizontal primes have positive degree).
* `faltingsZeta_irreducible_pole`: for `d ≥ 2g`, the irreducible flat series `ζ̃(L, d, s)` (sum over
  horizontal prime divisors of degree `d`) satisfies `(s − s₀) ζ̃(L, d, s) → ρ̃ > 0`, with
  `s₀ = (d + 1 − g)/r`; and there are infinitely many horizontal prime divisors of degree `d`
  (`faltingsZeta_infinitely_many_irreducible`).

## Inputs

Besides the inputs of the Corollary (d10, the curve facts, Theorem 8 inputs in degree `d` and in
the proper degrees), two named Props:
* `FaltingsZetaHorizontalDegreePos`: every horizontal prime has positive generic degree
  (`[K(p) : K] ≥ 1`; in the tree this degree is the rank of the unit `H⁰` of the horizontal
  Cartier divisor, `RR.primeGenericDegree_eq_unitRank`, and its positivity is not yet proved);
* `FaltingsZetaVerticalConvergence L σ`: the vertical series converges at `σ = s₀` (an Euler
  product over the finite places; it converges for `s r > 1` because `⟨L, c⟩ ≥ log N𝔭` for the
  components not perpendicular to `L`, `faltingsZeta_log_norm_le_pair`, and `s₀ r = d + 1 − g > 1`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology

namespace ArithCoh.Faltings.Zeta

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-! ### Flat and vertical parts of a finite divisor -/

/-- The flat (horizontal) part of a finite divisor. -/
def faltingsZetaFlatPart (d : RR.Prime C →₀ ℤ) : RR.Prime C →₀ ℤ :=
  d.filter (fun p => (C.f p.1).asIdeal = ⊥)

/-- The vertical part of a finite divisor. -/
def faltingsZetaVertPart (d : RR.Prime C →₀ ℤ) : RR.Prime C →₀ ℤ :=
  d.filter (fun p => ¬ (C.f p.1).asIdeal = ⊥)

theorem faltingsZeta_flat_add_vert (d : RR.Prime C →₀ ℤ) :
    faltingsZetaFlatPart C d + faltingsZetaVertPart C d = d :=
  Finsupp.filter_pos_add_filter_neg _ _

theorem faltingsZetaFlatPart_add (a b : RR.Prime C →₀ ℤ) :
    faltingsZetaFlatPart C (a + b) = faltingsZetaFlatPart C a + faltingsZetaFlatPart C b :=
  Finsupp.filter_add

theorem faltingsZetaVertPart_add (a b : RR.Prime C →₀ ℤ) :
    faltingsZetaVertPart C (a + b) = faltingsZetaVertPart C a + faltingsZetaVertPart C b :=
  Finsupp.filter_add

theorem faltingsZetaFlatPart_vertPart (d : RR.Prime C →₀ ℤ) :
    faltingsZetaFlatPart C (faltingsZetaVertPart C d) = 0 := by
  ext p
  simp only [faltingsZetaFlatPart, faltingsZetaVertPart, Finsupp.filter_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> simp_all

theorem faltingsZetaVertPart_flatPart (d : RR.Prime C →₀ ℤ) :
    faltingsZetaVertPart C (faltingsZetaFlatPart C d) = 0 := by
  ext p
  simp only [faltingsZetaFlatPart, faltingsZetaVertPart, Finsupp.filter_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> simp_all

theorem faltingsZetaFlatPart_nonneg {d : RR.Prime C →₀ ℤ} (hd : 0 ≤ d) :
    0 ≤ faltingsZetaFlatPart C d := fun p => by
  simp only [faltingsZetaFlatPart, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> first | exact hd p | exact le_rfl

theorem faltingsZetaVertPart_nonneg {d : RR.Prime C →₀ ℤ} (hd : 0 ≤ d) :
    0 ≤ faltingsZetaVertPart C d := fun p => by
  simp only [faltingsZetaVertPart, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> first | exact hd p | exact le_rfl

theorem faltingsZetaFlatPart_idem (d : RR.Prime C →₀ ℤ) :
    faltingsZetaFlatPart C (faltingsZetaFlatPart C d) = faltingsZetaFlatPart C d := by
  ext p
  simp only [faltingsZetaFlatPart, Finsupp.filter_apply]
  split_ifs <;> rfl

theorem faltingsZetaVertPart_idem (d : RR.Prime C →₀ ℤ) :
    faltingsZetaVertPart C (faltingsZetaVertPart C d) = faltingsZetaVertPart C d := by
  ext p
  simp only [faltingsZetaVertPart, Finsupp.filter_apply]
  split_ifs <;> rfl

/-- A flat divisor (`flat H = H`) is supported on horizontal primes. -/
theorem faltingsZeta_horizontal_of_mem_support_flat {H : RR.Prime C →₀ ℤ}
    (hH : faltingsZetaFlatPart C H = H) {p : RR.Prime C} (hp : p ∈ H.support) :
    (C.f p.1).asIdeal = ⊥ := by
  rw [← hH] at hp
  unfold faltingsZetaFlatPart at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

section Integral
variable [IsIntegral C.X]
variable
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **Named input**: every horizontal prime has positive generic degree. -/
def FaltingsZetaHorizontalDegreePos : Prop :=
  ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ → 0 < RR.primeGenericDegree C hregular hdim p

theorem faltingsZetaDegree_vertPart (d : RR.Prime C →₀ ℤ) :
    faltingsZetaDegree C hregular hdim (faltingsZetaVertPart C d) = 0 := by
  unfold faltingsZetaDegree finiteGenericDegree Finsupp.sum
  apply Finset.sum_eq_zero
  intro p hp
  unfold faltingsZetaVertPart at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  show _ * RR.primeGenericDegree C hregular hdim p = 0
  rw [RR.primeGenericDegree_vertical C hregular hdim p hp.2, mul_zero]

theorem faltingsZetaDegree_flatPart (d : RR.Prime C →₀ ℤ) :
    faltingsZetaDegree C hregular hdim (faltingsZetaFlatPart C d) =
      faltingsZetaDegree C hregular hdim d := by
  have h := congrArg (faltingsZetaDegreeHom C hregular hdim) (faltingsZeta_flat_add_vert C d)
  rw [map_add, faltingsZetaDegreeHom_apply, faltingsZetaDegreeHom_apply,
    faltingsZetaDegreeHom_apply, faltingsZetaDegree_vertPart, add_zero] at h
  exact h

theorem faltingsZetaDegree_single (p : RR.Prime C) :
    faltingsZetaDegree C hregular hdim (Finsupp.single p 1) = RR.primeGenericDegree C hregular hdim p := by
  unfold faltingsZetaDegree finiteGenericDegree
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-- A flat effective divisor of degree `0` is `0` (positivity of horizontal degrees). -/
theorem faltingsZeta_flat_eq_zero_of_degree (hpos : FaltingsZetaHorizontalDegreePos C hregular hdim)
    {H : RR.Prime C →₀ ℤ} (hH0 : 0 ≤ H) (hH : faltingsZetaFlatPart C H = H)
    (hdeg : faltingsZetaDegree C hregular hdim H = 0) : H = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hterm : ∀ q ∈ H.support, 0 < (H q : ℝ) * RR.primeGenericDegree C hregular hdim q := by
    intro q hq
    have h1 : 0 < H q := lt_of_le_of_ne (hH0 q) (Ne.symm (Finsupp.mem_support_iff.mp hq))
    exact mul_pos (by exact_mod_cast h1)
      (hpos q (faltingsZeta_horizontal_of_mem_support_flat C hH hq))
  have hsum : 0 < faltingsZetaDegree C hregular hdim H := by
    unfold faltingsZetaDegree finiteGenericDegree Finsupp.sum
    exact Finset.sum_pos hterm ⟨p, hp⟩
  linarith

/-- The effective flat divisors of degree `n`. -/
def faltingsZetaFlatDivisors (n : ℕ) : Set (RR.Prime C →₀ ℤ) :=
  {H | 0 ≤ H ∧ faltingsZetaFlatPart C H = H ∧ faltingsZetaDegree C hregular hdim H = n}

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsZetaIrreducibleTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)

local notation "ClassZ" => FaltingsZetaClass C hregular hdim hSmooth P A hConnected L

/-- The effective vertical classes (index set of `Z_vert = ζ(L, 0, ·)`). -/
def faltingsZetaVerticalClasses : Set ClassZ :=
  {x | ∃ v : RR.Prime C →₀ ℤ, 0 ≤ v ∧ faltingsZetaVertPart C v = v ∧ (v : ClassZ) = x}

/-- The vertical series `Z_vert(s) = Σ_{V ≥ 0 vertical, mod (−2)} exp(−s⟨L, V⟩)`. -/
def faltingsZetaVerticalReal (s : ℝ) : ℝ :=
  arithmeticDivisorWeightedSeries
    (fun x : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L =>
      faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1) s

/-- The flat series `Z_flat(n, s) = Σ_{H ≥ 0 flat, deg H = n} exp(−s⟨L, H⟩)`. -/
def faltingsZetaFlatReal (n : ℕ) (s : ℝ) : ℝ :=
  arithmeticDivisorWeightedSeries
    (fun H : faltingsZetaFlatDivisors C hregular hdim n =>
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1) s

/-- `H` is irreducible: a single horizontal prime with multiplicity one. -/
def FaltingsZetaIrreducibleFlat {n : ℕ} (H : faltingsZetaFlatDivisors C hregular hdim n) : Prop :=
  ∃ p : RR.Prime C, H.1 = Finsupp.single p 1

/-- `ζ̃(L, n, s)`: the series over the irreducible flat divisors of degree `n`. -/
def faltingsZetaIrreducibleReal (n : ℕ) (s : ℝ) : ℝ :=
  arithmeticDivisorExceptionalSeries (FaltingsZetaIrreducibleFlat C hregular hdim)
    (fun H : faltingsZetaFlatDivisors C hregular hdim n =>
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1) s

/-- **Named input**: the vertical series converges at `σ`. -/
def FaltingsZetaVerticalConvergence (σ : ℝ) : Prop :=
  Summable (fun x : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L =>
    Real.exp (-σ * faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1))

/-! ### The factorization -/

theorem faltingsZeta_lattice_flatPart (e : RR.Prime C →₀ ℤ)
    (he : e ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaFlatPart C e = 0 := by
  ext p
  simp only [faltingsZetaFlatPart, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hp
  · by_contra hne
    have hmem := (mem_faltingsZetaMinusTwoLattice_iff C hregular hdim hSmooth P A hConnected L e).mp
      he (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
    exact ((mem_faltingsZetaMinusTwoSet_iff C hregular hdim hSmooth P A hConnected L p).mp hmem).1 hp
  · rfl

theorem faltingsZeta_lattice_vertPart (e : RR.Prime C →₀ ℤ)
    (he : e ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaVertPart C e = e := by
  have h := faltingsZeta_flat_add_vert C e
  rw [faltingsZeta_lattice_flatPart C hregular hdim hSmooth P A hConnected L e he, zero_add] at h
  exact h

/-- A chosen effective representative of an effective class. -/
def faltingsZetaEffRep (x : ClassZ)
    (hx : x ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L) :
    RR.Prime C →₀ ℤ :=
  Classical.choose (AddSubmonoid.mem_map.mp hx)

theorem faltingsZetaEffRep_spec (x : ClassZ)
    (hx : x ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L) :
    0 ≤ faltingsZetaEffRep C hregular hdim hSmooth P A hConnected L x hx ∧
      ((faltingsZetaEffRep C hregular hdim hSmooth P A hConnected L x hx : RR.Prime C →₀ ℤ) :
        ClassZ) = x := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (AddSubmonoid.mem_map.mp hx)
  exact ⟨(mem_faltingsZetaEffectiveCone C _).mp h1, h2⟩

/-- **The flat/vertical factorization of the effective classes of degree `n`.** -/
def faltingsZetaFlatVerticalEquiv (n : ℕ) :
    faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n ≃
      faltingsZetaFlatDivisors C hregular hdim n ×
        faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L where
  toFun x :=
    let d := faltingsZetaEffRep C hregular hdim hSmooth P A hConnected L x.1 x.2.1
    have hd := faltingsZetaEffRep_spec C hregular hdim hSmooth P A hConnected L x.1 x.2.1
    (⟨faltingsZetaFlatPart C d, faltingsZetaFlatPart_nonneg C hd.1, faltingsZetaFlatPart_idem C d,
      by
        rw [faltingsZetaDegree_flatPart, ← faltingsZetaClassDegree_mk C hregular hdim hSmooth P A
          hConnected L, hd.2]
        exact x.2.2⟩,
     ⟨(faltingsZetaVertPart C d : ClassZ), faltingsZetaVertPart C d,
      faltingsZetaVertPart_nonneg C hd.1, faltingsZetaVertPart_idem C d, rfl⟩)
  invFun p :=
    ⟨((p.1.1 : RR.Prime C →₀ ℤ) : ClassZ) + p.2.1, by
      obtain ⟨v, hv0, hvv, hveq⟩ := p.2.2
      refine ⟨AddSubmonoid.add_mem _ ⟨p.1.1, (mem_faltingsZetaEffectiveCone C _).mpr p.1.2.1, rfl⟩
        ⟨v, (mem_faltingsZetaEffectiveCone C _).mpr hv0, hveq⟩, ?_⟩
      rw [map_add, ← hveq, faltingsZetaClassDegree_mk, faltingsZetaClassDegree_mk, ← hvv,
        faltingsZetaDegree_vertPart, add_zero]
      exact p.1.2.2.2⟩
  left_inv x := by
    apply Subtype.ext
    have hd := faltingsZetaEffRep_spec C hregular hdim hSmooth P A hConnected L x.1 x.2.1
    show ((faltingsZetaFlatPart C _ : RR.Prime C →₀ ℤ) : ClassZ) +
      ((faltingsZetaVertPart C _ : RR.Prime C →₀ ℤ) : ClassZ) = x.1
    rw [← QuotientAddGroup.mk_add, faltingsZeta_flat_add_vert]
    exact hd.2
  right_inv p := by
    obtain ⟨⟨H, hH0, hHH, hHdeg⟩, ⟨vx, v, hv0, hvv, hveq⟩⟩ := p
    have hmem : ((H : ClassZ) + vx) ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A
        hConnected L :=
      AddSubmonoid.add_mem _ ⟨H, (mem_faltingsZetaEffectiveCone C _).mpr hH0, rfl⟩
        ⟨v, (mem_faltingsZetaEffectiveCone C _).mpr hv0, hveq⟩
    set r := faltingsZetaEffRep C hregular hdim hSmooth P A hConnected L ((H : ClassZ) + vx) hmem
      with hr
    have hrs := faltingsZetaEffRep_spec C hregular hdim hSmooth P A hConnected L _ hmem
    have hq : ((H + v : RR.Prime C →₀ ℤ) : ClassZ) = (r : ClassZ) := by
      rw [hrs.2, QuotientAddGroup.mk_add, hveq]
    have he : -(H + v) + r ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L :=
      QuotientAddGroup.eq.mp hq
    set e := -(H + v) + r with hedef
    have hre : r = H + v + e := by rw [hedef]; abel
    have hflatH : faltingsZetaVertPart C H = 0 := by
      rw [← hHH]; exact faltingsZetaVertPart_flatPart C H
    have hflatv : faltingsZetaFlatPart C v = 0 := by
      rw [← hvv]; exact faltingsZetaFlatPart_vertPart C v
    have h1 : faltingsZetaFlatPart C r = H := by
      rw [hre, faltingsZetaFlatPart_add, faltingsZetaFlatPart_add, hHH, hflatv,
        faltingsZeta_lattice_flatPart C hregular hdim hSmooth P A hConnected L e he, add_zero, add_zero]
    have h2 : ((faltingsZetaVertPart C r : RR.Prime C →₀ ℤ) : ClassZ) = vx := by
      rw [hre, faltingsZetaVertPart_add, faltingsZetaVertPart_add, hflatH, hvv,
        faltingsZeta_lattice_vertPart C hregular hdim hSmooth P A hConnected L e he, zero_add,
        QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff e).mpr he, add_zero, hveq]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact h1
    · exact h2

/-- Heights add under the factorization. -/
theorem faltingsZetaFlatVerticalEquiv_height (n : ℕ)
    (p : faltingsZetaFlatDivisors C hregular hdim n ×
      faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n
        ((faltingsZetaFlatVerticalEquiv C hregular hdim hSmooth P A hConnected L n).symm p) =
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L p.1.1 +
        faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L p.2.1 := by
  show faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L
    (((p.1.1 : RR.Prime C →₀ ℤ) : ClassZ) + p.2.1) = _
  rw [map_add, faltingsZetaClassHeight_mk]

/-- The zero vertical class. -/
def faltingsZetaVerticalZero : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L :=
  ⟨0, 0, le_rfl, Finsupp.filter_zero _, by simp⟩

theorem faltingsZetaVerticalZero_height :
    faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L
      (faltingsZetaVerticalZero C hregular hdim hSmooth P A hConnected L).1 = 0 :=
  map_zero _

/-- **The factorization** `ζ_ℝ(L, n, s) = Z_vert(s) · Z_flat(n, s)` (p.423), at every `s` where
`ζ_ℝ(L, n, s)` converges, if the index set is nonempty. Also the summability of both factors. -/
theorem faltingsZeta_flat_vertical_factorization (n : ℕ) (s : ℝ)
    (hsum : Summable (fun x => Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x)))
    (hne : Nonempty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n)) :
    Summable (fun H : faltingsZetaFlatDivisors C hregular hdim n =>
        Real.exp (-s * faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1)) ∧
    Summable (fun x : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L =>
        Real.exp (-s * faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1)) ∧
    faltingsZetaReal C hregular hdim hSmooth P A hConnected L n s =
      faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L s *
        faltingsZetaFlatReal C hregular hdim hSmooth P A hConnected L n s := by
  set Φ := faltingsZetaFlatVerticalEquiv C hregular hdim hSmooth P A hConnected L n with hΦ
  let f : faltingsZetaFlatDivisors C hregular hdim n → ℝ := fun H =>
    Real.exp (-s * faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1)
  let g : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L → ℝ := fun x =>
    Real.exp (-s * faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1)
  have hterm : ∀ p, Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n
      (Φ.symm p)) = f p.1 * g p.2 := by
    intro p
    rw [faltingsZetaFlatVerticalEquiv_height, ← Real.exp_add]
    congr 1; ring
  have hprod : Summable (fun p : faltingsZetaFlatDivisors C hregular hdim n ×
      faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L => f p.1 * g p.2) :=
    ((Φ.symm.summable_iff).mpr hsum).congr hterm
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = faltingsZetaVerticalZero C hregular hdim hSmooth P A hConnected L :=
    ⟨_, rfl⟩
  have hg0 : g v0 = 1 := by
    rw [hv0]
    show Real.exp (-s * faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L
      (faltingsZetaVerticalZero C hregular hdim hSmooth P A hConnected L).1) = 1
    rw [faltingsZetaVerticalZero_height, mul_zero, Real.exp_zero]
  have hinj1 : Function.Injective
      (fun H : faltingsZetaFlatDivisors C hregular hdim n => (H, v0)) :=
    fun a b h => congrArg Prod.fst h
  have hf : Summable f := by
    refine (hprod.comp_injective hinj1).congr (fun H => ?_)
    show f H * g v0 = f H
    rw [hg0, mul_one]
  obtain ⟨x₀⟩ := hne
  set H₀ := (Φ x₀).1
  have hinj2 : Function.Injective
      (fun v : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L => (H₀, v)) :=
    fun a b h => congrArg Prod.snd h
  have hgsum : Summable g := by
    refine ((hprod.comp_injective hinj2).div_const (f H₀)).congr (fun v => ?_)
    show f H₀ * g v / f H₀ = g v
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  refine ⟨hf, hgsum, ?_⟩
  have hnf : Summable (fun H => ‖f H‖) := hf.congr (fun H => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hng : Summable (fun v => ‖g v‖) := hgsum.congr (fun v => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  unfold faltingsZetaReal faltingsZetaVerticalReal faltingsZetaFlatReal arithmeticDivisorWeightedSeries
  rw [mul_comm, tsum_mul_tsum_of_summable_norm hnf hng, ← Φ.symm.tsum_eq]
  exact tsum_congr hterm

/-! ### The irreducible flat series -/

/-- The reducible bound near the abscissa, from the convolution majorant and Theorem 8 in the
proper degrees. -/
theorem faltingsZeta_reducible_bounded
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d)
    (hconv : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaConvergence C hregular hdim hSmooth P A hConnected L j) :
    ∃ B : ℝ, ∀ s, faltingsZetaAbscissa C hregular hdim L d < s →
      faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L d s ≤ B := by
  set σ := faltingsZetaAbscissa C hregular hdim L d
  have hlt : ∀ j ∈ properDegreeSplits d, faltingsZetaAbscissa C hregular hdim L j < σ := fun j hj' =>
    faltingsZetaAbscissa_lt_of_proper C hregular hdim hSmooth P A hConnected L h hF d j hd
      ((mem_properDegreeSplits_iff d j).mp hj').2 hex
  have hsplit_mem : ∀ j ∈ properDegreeSplits d, d - j ∈ properDegreeSplits d := by
    intro j hj'
    rw [mem_properDegreeSplits_iff] at hj' ⊢
    omega
  have hw := faltingsZetaWeight_nonneg C hregular hdim hSmooth P A hConnected L h
  refine ⟨∑ j ∈ properDegreeSplits d,
    faltingsZetaReal C hregular hdim hSmooth P A hConnected L j σ *
      faltingsZetaReal C hregular hdim hSmooth P A hConnected L (d - j) σ, fun s hs => ?_⟩
  have hbd : ∀ j ∈ properDegreeSplits d,
      0 ≤ faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s ∧
      faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s ≤
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L j σ := fun j hj' =>
    ⟨arithmeticDivisorWeightedSeries_nonneg _ _,
      arithmeticDivisorWeightedSeries_antitone _ (hw j) hs.le (hconv j hj' σ (hlt j hj'))⟩
  obtain ⟨-, hle⟩ := faltingsZeta_reducible_le_convolution C hregular hdim hSmooth P A hConnected L
    d s (fun j hj' => hconv j hj' s (lt_trans (hlt j hj') hs))
  refine hle.trans (Finset.sum_le_sum (fun j hj' => ?_))
  obtain ⟨a0, a1⟩ := hbd j hj'
  obtain ⟨b0, b1⟩ := hbd (d - j) (hsplit_mem j hj')
  exact mul_le_mul a1 b1 b0 (a0.trans a1)

/-- **Row Z16** (p.423): for `d ≥ 2g`, `(s − s₀) ζ̃(L, d, s)` tends to a positive limit as `s → s₀⁺`,
where `ζ̃` is the series over the horizontal prime divisors of degree `d` and
`s₀ = (d + 1 − g)/r`. -/
theorem faltingsZeta_irreducible_pole
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (hpos : FaltingsZetaHorizontalDegreePos C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (hj : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L j ∨
        IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j))
    (hvert : FaltingsZetaVerticalConvergence C hregular hdim hSmooth P A hConnected L
      (faltingsZetaAbscissa C hregular hdim L d)) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun s => (s - faltingsZetaAbscissa C hregular hdim L d) *
          faltingsZetaIrreducibleReal C hregular hdim hSmooth P A hConnected L d s)
        (𝓝[>] (faltingsZetaAbscissa C hregular hdim L d)) (𝓝 ρ) := by
  have hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d := by
    obtain ⟨Q, hQ, -, -⟩ := h8
    obtain ⟨c, -⟩ := hQ.sup_attained
    exact ⟨Q.rep c, hQ.rep_degree c⟩
  refine ⟨faltingsZetaAbscissa_eq_basePole C hregular hdim L hF d hd hex, ?_⟩
  set σ := faltingsZetaAbscissa C hregular hdim L d with hσ
  obtain ⟨hsum8, ρ, hρ, hlim8⟩ := faltingsZeta_theorem8_real C hregular hdim hSmooth P A hConnected L
    h d h8
  -- nonemptiness of the index set, from the positive limit
  have hne : Nonempty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 : ∀ s, faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s = 0 := fun s => by
      simp [faltingsZetaReal, arithmeticDivisorWeightedSeries]
    have : Tendsto (fun s => (s - σ) * faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s)
        (𝓝[>] σ) (𝓝 0) := by simp only [h0, mul_zero]; exact tendsto_const_nhds
    exact hρ.ne' (tendsto_nhds_unique hlim8 this)
  have hconv : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaConvergence C hregular hdim hSmooth P A hConnected L j := by
    intro j hj'
    rcases hj j hj' with hI | hE
    · exact faltingsZetaConvergence_of_inputs C hregular hdim hSmooth P A hConnected L h j hI
    · exact faltingsZetaConvergence_of_isEmpty C hregular hdim hSmooth P A hConnected L j hE
  obtain ⟨B, hB⟩ := faltingsZeta_reducible_bounded C hregular hdim hSmooth P A hConnected L h hF d hd
    hex hconv
  set Φ := faltingsZetaFlatVerticalEquiv C hregular hdim hSmooth P A hConnected L d
  -- the vertical factor at `σ`
  have hvnn : ∀ x : faltingsZetaVerticalClasses C hregular hdim hSmooth P A hConnected L,
      0 ≤ faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1 := by
    rintro ⟨x, v, hv0, -, rfl⟩
    exact faltingsZetaClassHeight_nonneg C hregular hdim hSmooth P A hConnected L h _
      ⟨v, (mem_faltingsZetaEffectiveCone C _).mpr hv0, rfl⟩
  have hZvert : Tendsto (faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L) (𝓝[>] σ)
      (𝓝 (faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L σ)) := by
    unfold faltingsZetaVerticalReal arithmeticDivisorWeightedSeries
    refine tendsto_tsum_of_dominated_convergence hvert (fun x => ?_) ?_
    · exact ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).tendsto _).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact arithmeticDivisorWeight_term_antitone _ hvnn (le_of_lt hs) x
  have hzpos : 0 < faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L σ := by
    unfold faltingsZetaVerticalReal arithmeticDivisorWeightedSeries
    exact hvert.tsum_pos (fun _ => (Real.exp_pos _).le)
      (faltingsZetaVerticalZero C hregular hdim hSmooth P A hConnected L) (Real.exp_pos _)
  -- the flat reducible part is dominated by the reducible series
  let irr := FaltingsZetaIrreducibleFlat C hregular hdim (n := d)
  let wflat := fun H : faltingsZetaFlatDivisors C hregular hdim d =>
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1
  set v0 := faltingsZetaVerticalZero C hregular hdim hSmooth P A hConnected L
  have hred_of : ∀ H : {H : faltingsZetaFlatDivisors C hregular hdim d // ¬ irr H},
      FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L (Φ.symm (H.1, v0)).1 := by
    rintro ⟨⟨H, hH0, hHH, hHdeg⟩, hnirr⟩
    have hdpos : 0 < d := by have := h.one_le_genus; omega
    have hHne : H ≠ 0 := by
      rintro rfl
      have : faltingsZetaDegree C hregular hdim (0 : RR.Prime C →₀ ℤ) = 0 := by
        simp [faltingsZetaDegree, finiteGenericDegree]
      rw [this] at hHdeg
      have : (0 : ℝ) < d := by exact_mod_cast hdpos
      linarith
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hHne
    have hphor := faltingsZeta_horizontal_of_mem_support_flat C hHH hp
    have hHp : 1 ≤ H p := lt_of_le_of_ne (hH0 p) (Ne.symm (Finsupp.mem_support_iff.mp hp))
    set b := H - Finsupp.single p 1 with hb
    have hb0 : 0 ≤ b := fun q => by
      simp only [hb, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Finsupp.coe_zero,
        Pi.zero_apply]
      split_ifs with hq
      · subst hq; linarith
      · simpa using hH0 q
    have hbflat : faltingsZetaFlatPart C b = b := by
      have h1 : faltingsZetaFlatPart C (Finsupp.single p 1) = Finsupp.single p 1 := by
        ext q
        simp only [faltingsZetaFlatPart, Finsupp.filter_apply]
        by_cases hq : (C.f q.1).asIdeal = ⊥
        · rw [if_pos hq]
        · rw [if_neg hq, Finsupp.single_apply, if_neg]
          rintro rfl
          exact hq hphor
      have h2 : faltingsZetaFlatPart C b + Finsupp.single p 1 = b + Finsupp.single p 1 := by
        have h3 := faltingsZetaFlatPart_add C b (Finsupp.single p 1)
        rw [h1, hb, sub_add_cancel, hHH] at h3
        rw [hb, sub_add_cancel]
        exact h3.symm
      exact add_right_cancel h2
    have hdeg_add : faltingsZetaDegree C hregular hdim H =
        faltingsZetaDegree C hregular hdim b + RR.primeGenericDegree C hregular hdim p := by
      rw [← faltingsZetaDegree_single, ← faltingsZetaDegreeHom_apply, ← faltingsZetaDegreeHom_apply,
        ← faltingsZetaDegreeHom_apply, ← map_add, hb, sub_add_cancel]
    have hbpos : 0 < faltingsZetaDegree C hregular hdim b := by
      rcases lt_or_eq_of_le (show 0 ≤ faltingsZetaDegree C hregular hdim b from by
        obtain ⟨k, hk⟩ := faltingsZetaDegree_nat_of_nonneg C hregular hdim b hb0
        rw [hk]; exact Nat.cast_nonneg k) with hlt | heq
      · exact hlt
      · exfalso
        have hb' := faltingsZeta_flat_eq_zero_of_degree C hregular hdim hpos hb0 hbflat heq.symm
        apply hnirr
        refine ⟨p, ?_⟩
        show H = Finsupp.single p 1
        rw [hb] at hb'
        exact sub_eq_zero.mp hb'
    refine ⟨((Finsupp.single p 1 : RR.Prime C →₀ ℤ) : ClassZ),
      ⟨_, (mem_faltingsZetaEffectiveCone C _).mpr (Finsupp.single_nonneg.mpr zero_le_one), rfl⟩,
      (b : ClassZ), ⟨b, (mem_faltingsZetaEffectiveCone C _).mpr hb0, rfl⟩, ?_, ?_, ?_⟩
    · rw [faltingsZetaClassDegree_mk, faltingsZetaDegree_single]
      exact hpos p hphor
    · rw [faltingsZetaClassDegree_mk]; exact hbpos
    · show _ = ((H : RR.Prime C →₀ ℤ) : ClassZ) + (0 : ClassZ)
      rw [add_zero, ← QuotientAddGroup.mk_add, hb, add_sub_cancel]
  -- `(s − σ) Z_redflat(s) → 0`
  have hredflat_le : ∀ s, σ < s →
      arithmeticDivisorExceptionalSeries (fun H => ¬ irr H) wflat s ≤
        faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L d s := by
    intro s hs
    have hfull := hsum8 s hs
    let ι : {H : faltingsZetaFlatDivisors C hregular hdim d // ¬ irr H} →
        {x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d //
          FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1} :=
      fun H => ⟨Φ.symm (H.1, v0), hred_of H⟩
    have hι : Function.Injective ι := by
      intro a b hab
      have h1 : Φ.symm (a.1, v0) = Φ.symm (b.1, v0) := congrArg Subtype.val hab
      exact Subtype.ext (Prod.ext_iff.mp (Φ.symm.injective h1)).1
    have hgsum : Summable (fun x : {x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A
        hConnected L d // FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1} =>
        Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d x.1)) :=
      hfull.subtype _
    have hval : ∀ H, Real.exp (-s * wflat H.1) =
        Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d (ι H).1) := by
      intro H
      show _ = Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d
        (Φ.symm (H.1, v0)))
      rw [faltingsZetaFlatVerticalEquiv_height, faltingsZetaVerticalZero_height, add_zero]
    have hfsum : Summable (fun H : {H : faltingsZetaFlatDivisors C hregular hdim d // ¬ irr H} =>
        Real.exp (-s * wflat H.1)) :=
      (hgsum.comp_injective hι).congr (fun H => (hval H).symm)
    exact Summable.tsum_le_tsum_of_inj ι hι (fun _ _ => (Real.exp_pos _).le)
      (fun H => (hval H).le) hfsum hgsum
  have hredflat_nn : ∀ s, 0 ≤ arithmeticDivisorExceptionalSeries (fun H => ¬ irr H) wflat s :=
    fun s => tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hReducible : Tendsto (fun s => (s - σ) * arithmeticDivisorExceptionalSeries
      (fun H => ¬ irr H) wflat s) (𝓝[>] σ) (𝓝 0) := by
    have hupper : Tendsto (fun s : ℝ => (s - σ) * max B 0) (𝓝[>] σ) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => (s - σ) * max B 0) (𝓝 σ) (𝓝 ((σ - σ) * max B 0)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).tendsto σ
      rw [sub_self, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (hredflat_nn s)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_le_mul_of_nonneg_left (((hredflat_le s hs).trans (hB s hs)).trans (le_max_left _ _))
        (sub_nonneg.mpr (le_of_lt hs))
  -- the decomposition
  have hDecomposition : ∀ᶠ s in 𝓝[>] σ,
      faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s =
        faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L s *
          (faltingsZetaIrreducibleReal C hregular hdim hSmooth P A hConnected L d s +
            arithmeticDivisorExceptionalSeries (fun H => ¬ irr H) wflat s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hf, -, heq⟩ := faltingsZeta_flat_vertical_factorization C hregular hdim hSmooth P A
      hConnected L d s (hsum8 s hs) hne
    rw [heq]
    congr 1
    unfold faltingsZetaFlatReal faltingsZetaIrreducibleReal arithmeticDivisorWeightedSeries
      arithmeticDivisorExceptionalSeries
    exact (hf.tsum_subtype_add_tsum_subtype_compl {H | irr H}).symm
  obtain ⟨hlimirr, hposirr⟩ := irreducible_series_positive_pole_of_factorization
    (faltingsZetaReal C hregular hdim hSmooth P A hConnected L d)
    (faltingsZetaVerticalReal C hregular hdim hSmooth P A hConnected L)
    (faltingsZetaIrreducibleReal C hregular hdim hSmooth P A hConnected L d)
    (arithmeticDivisorExceptionalSeries (fun H => ¬ irr H) wflat)
    σ ρ _ hρ hzpos hlim8 hZvert hReducible hDecomposition
  exact ⟨_, hposirr, hlimirr⟩

/-- **Infinitely many irreducible divisors** (p.423): for `d ≥ 2g`, under the inputs of
`faltingsZeta_irreducible_pole`, there are infinitely many horizontal prime divisors of generic
degree `d`. -/
theorem faltingsZeta_infinitely_many_irreducible
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (hpos : FaltingsZetaHorizontalDegreePos C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (hj : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L j ∨
        IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j))
    (hvert : FaltingsZetaVerticalConvergence C hregular hdim hSmooth P A hConnected L
      (faltingsZetaAbscissa C hregular hdim L d)) :
    Infinite {p : RR.Prime C // (C.f p.1).asIdeal = ⊥ ∧
      RR.primeGenericDegree C hregular hdim p = d} := by
  obtain ⟨-, ρ, hρ, hlim⟩ := faltingsZeta_irreducible_pole C hregular hdim hSmooth P A hConnected L
    h hF hpos d hd h8 hj hvert
  have hInf := infinitely_many_irreducibles_of_positive_pole
    (fun H : {H : faltingsZetaFlatDivisors C hregular hdim d //
      FaltingsZetaIrreducibleFlat C hregular hdim H} =>
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H.1.1) _ ρ hρ hlim
  let toPrime : {H : faltingsZetaFlatDivisors C hregular hdim d //
      FaltingsZetaIrreducibleFlat C hregular hdim H} →
      {p : RR.Prime C // (C.f p.1).asIdeal = ⊥ ∧ RR.primeGenericDegree C hregular hdim p = d} :=
    fun H => ⟨Classical.choose H.2, by
      have hs := Classical.choose_spec H.2
      generalize Classical.choose H.2 = p at hs ⊢
      obtain ⟨_, hHH, hHdeg⟩ := H.1.2
      refine ⟨faltingsZeta_horizontal_of_mem_support_flat C hHH (by
        rw [hs, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero), ?_⟩
      rw [← faltingsZetaDegree_single, ← hs]
      exact hHdeg⟩
  have hinj : Function.Injective toPrime := by
    intro a b hab
    have h1 : Classical.choose a.2 = Classical.choose b.2 := congrArg Subtype.val hab
    have ha := Classical.choose_spec a.2
    have hb := Classical.choose_spec b.2
    exact Subtype.ext (Subtype.ext (by rw [ha, hb, h1]))
  exact Infinite.of_injective toPrime hinj

end Integral

end ArithCoh.Faltings.Zeta
