import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch
import RequestProject.Faltings.Calculus.ArakelovDecomposition
import RequestProject.Faltings.Calculus.SectionMoveBridge
import RequestProject.Faltings.Calculus.FibreComponentGeometry
import RequestProject.Faltings.Calculus.InfiniteMoveArchimedean

/-!
# Arithmetic Riemann–Roch: reachability from the geometric inputs
(Faltings, *Calculus on Arithmetic Surfaces*, §4, pp. 405–406)

## What was open

`ArithmeticRiemannRoch.lean` proves the defect `χ(D) − (½(D, D−ω) + χ(𝒪))`
vanishes on `Reachable R d` divisors, and deduces Theorem 3 under the
uninterpreted hypothesis `hreach : ∀ d, Reachable R d`. The audit flagged
that the geometric decomposition and the change laws were not produced:
`hreach` was assumed, not derived.

## What this file does

1. **Produces the decomposition.** `ArakelovDecomposition.lean` proves
   `formalArakelov_decompose_moves`: every
   `D = FormalArakelovDivisor Prime InfinitePlace` is a sum of single-prime
   finite pieces (horizontal or vertical) and single-place infinite pieces.
   Here we turn each piece into `Reachable` moves:
   - horizontal prime `p` with multiplicity `n : ℤ`: `n`-fold section move
     (forward for `n > 0`, backward for `n < 0`);
   - vertical prime: `n`-fold fibre-component move;
   - infinite place `v` with real coefficient `r`: one infinite-fibre move
     (real coefficients need no sign split).

2. **Names the geometric inputs precisely.** `RRReachabilityInputs`
   packages exactly what the paper's §4 argument needs beyond the formal
   infrastructure:
   - `sectData`: for every horizontal prime, section-move data
     (Theorem 1(iii) + residue + §2; see `SectionMoveBridge.lean`,
     `sectionMoveData_of_geometricInput`);
   - `compData`: for every vertical prime, fibre-component data
     (Riemann–Roch for curves + adjunction; see
     `FibreComponentGeometry.lean`, `FibreComponentData.ofInput`);
   - `infData`: for every infinite place, infinite-fibre move data
     (§2 + Theorem 1(ii); see `InfiniteMoveArchimedean.lean`,
     `infFibreMoveData_of_scalingLaw`).
   The paper's "extend the ground field so horizontal primes are section
   images" is encoded in `sectData` (post-base-change form); base-change
   invariance of the defect itself is not formalized here.

3. **Discharges `hreach`.** `reachable_of_inputs : ∀ d, Reachable R d`
   from the inputs above, hence `arithmetic_riemann_roch_of_inputs`:
   Theorem 3 with no uninterpreted reachability hypothesis.

4. **Derives the fibre-multiple move.** `FibreMoveData.ofComponents`
   shows the paper's "easy to check (Riemann-Roch for curves)" fibre
   step is redundant: a full fibre is a sum of its components, and defect
   invariance under component moves (both directions) yields the
   `FibreMoveData.match_fibre` law.

No `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`. The remaining
`True`-free named hypotheses are exactly the paper's geometric inputs.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u v w

variable {Prime : Type u} [DecidableEq Prime]
variable {InfinitePlace : Type v} [DecidableEq InfinitePlace] [Fintype InfinitePlace]

/-- The paper's geometric inputs for the §4 reduction, at the level of
    Faltings' moves. Each field is a precise arithmetic-geometry input;
    the bridge files discharge them from Theorem 1(ii)/(iii), residue,
    §2, curve Riemann–Roch, and adjunction. -/
public structure RRReachabilityInputs
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace)) where
  /-- Horizontal/vertical classification of finite primes. -/
  IsHoriz : Prime → Prop
  /-- For every horizontal prime: section-move data with `sect` the prime
      divisor (paper §4: after extending the ground field, horizontal
      primes are section images). -/
  sectData : ∀ p : Prime, IsHoriz p →
    { S : SectionMoveData R // S.sect = finitePrime Prime InfinitePlace p }
  /-- For every vertical prime: fibre-component data with `comp` the prime
      divisor (paper §4: Riemann–Roch for curves + adjunction on `C`). -/
  compData : ∀ p : Prime, ¬ IsHoriz p →
    { C : FibreComponentData R // C.comp = finitePrime Prime InfinitePlace p }
  /-- For every infinite place: infinite-fibre move data with real
      coefficients (paper §2 + Theorem 1(ii)). -/
  infData : ∀ vv : InfinitePlace,
    { M : InfFibreMoveData R //
        M.infFibre = infiniteFibre Prime InfinitePlace vv }

/-! ## Divisor-group identities -/

/-- `includeFinite` preserves addition. -/
public theorem includeFinite_add (f₁ f₂ : FiniteWeilFormal Prime) :
    includeFinite Prime InfinitePlace (f₁ + f₂)
      = includeFinite Prime InfinitePlace f₁
        + includeFinite Prime InfinitePlace f₂ := by
  unfold includeFinite
  ext <;> simp

/-- `includeInfinite` preserves addition. -/
public theorem includeInfinite_add (r₁ r₂ : InfinitePlace → ℝ) :
    includeInfinite Prime InfinitePlace (r₁ + r₂)
      = includeInfinite Prime InfinitePlace r₁
        + includeInfinite Prime InfinitePlace r₂ := by
  unfold includeInfinite
  ext <;> simp

/-- `includeFinite` as an additive monoid hom. -/
public def includeFiniteHom :
    (Prime →₀ ℤ) →+ FormalArakelovDivisor Prime InfinitePlace where
  toFun := includeFinite Prime InfinitePlace
  map_zero' := rfl
  map_add' := includeFinite_add

/-- `includeInfinite` as an additive monoid hom. -/
public def includeInfiniteHom :
    (InfinitePlace → ℝ) →+ FormalArakelovDivisor Prime InfinitePlace where
  toFun := includeInfinite Prime InfinitePlace
  map_zero' := rfl
  map_add' := includeInfinite_add

/-- Integer multiples of a prime divisor: `n • [p] = [n·p]`. -/
public theorem zsmul_finitePrime (p : Prime) (n : ℤ) :
    n • finitePrime Prime InfinitePlace p
      = includeFinite Prime InfinitePlace (Finsupp.single p n) := by
  have h1 : n • Finsupp.single p (1 : ℤ) = Finsupp.single p n := by
    have h := map_zsmul (Finsupp.singleAddHom (M := ℤ) p) n (1 : ℤ)
    rw [show n • (1 : ℤ) = n from by simp] at h
    simpa only [Finsupp.singleAddHom_apply] using h.symm
  show n • includeFiniteHom (Finsupp.single p (1 : ℤ))
    = includeFiniteHom (Finsupp.single p n)
  rw [← map_zsmul includeFiniteHom, h1]

/-- An archimedean coefficient function is the sum of its single-place
    fibre symbols. -/
public theorem includeInfinite_eq_sum_infFibre (r : InfinitePlace → ℝ) :
    includeInfinite Prime InfinitePlace r
      = ∑ vv ∈ Finset.univ, infiniteFibre Prime InfinitePlace vv (r vv) := by
  have hfib : ∀ vv : InfinitePlace, infiniteFibre Prime InfinitePlace vv (r vv)
      = includeInfiniteHom (fun w => if w = vv then r vv else (0 : ℝ)) :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun vv _ => hfib vv), ← map_sum]
  congr 1
  funext w
  rw [Finset.sum_apply]
  have hbeta : (∑ vv ∈ Finset.univ, (fun w => if w = vv then r vv else (0:ℝ)) w)
      = ∑ vv ∈ Finset.univ, (if w = vv then r vv else (0:ℝ)) := rfl
  rw [hbeta, Finset.sum_ite_eq Finset.univ w r]
  simp

/-! ## Integer-multiple closure of the moves -/

/-- `Reachable` is closed under integer multiples of a section move. -/
public theorem reachable_add_zsmul_sect {D : Type w} [AddCommGroup D]
    (R : RRData.{w} D) (d : D) (S : SectionMoveData R) (hd : Reachable R d)
    (n : ℤ) : Reachable R (d + n • S.sect) := by
  have hpos : ∀ k : ℕ, Reachable R (d + (k : ℤ) • S.sect) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      have heq : d + ((k + 1 : ℕ) : ℤ) • S.sect
          = (d + (k : ℤ) • S.sect) + S.sect := by
        have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hcast, add_smul, one_smul]
        abel
      rw [heq]
      exact Reachable.add_sect S ih
  have hneg : ∀ k : ℕ, Reachable R (d + (-(k : ℤ)) • S.sect) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      have heq : d + (-((k + 1 : ℕ) : ℤ)) • S.sect
          = (d + (-(k : ℤ)) • S.sect) - S.sect := by
        have hcast : (-((k + 1 : ℕ) : ℤ) : ℤ) = (-(k : ℤ)) - 1 := by
          push_cast; ring
        rw [hcast, sub_smul, one_smul]
        abel
      rw [heq]
      exact Reachable.sub_sect S ih
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos k
  · exact hneg k

/-- `Reachable` is closed under integer multiples of a fibre-component move. -/
public theorem reachable_add_zsmul_comp {D : Type w} [AddCommGroup D]
    (R : RRData.{w} D) (d : D) (C : FibreComponentData R) (hd : Reachable R d)
    (n : ℤ) : Reachable R (d + n • C.comp) := by
  have hpos : ∀ k : ℕ, Reachable R (d + (k : ℤ) • C.comp) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      have heq : d + ((k + 1 : ℕ) : ℤ) • C.comp
          = (d + (k : ℤ) • C.comp) + C.comp := by
        have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hcast, add_smul, one_smul]
        abel
      rw [heq]
      exact Reachable.add_comp C ih
  have hneg : ∀ k : ℕ, Reachable R (d + (-(k : ℤ)) • C.comp) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      have heq : d + (-((k + 1 : ℕ) : ℤ)) • C.comp
          = (d + (-(k : ℤ)) • C.comp) - C.comp := by
        have hcast : (-((k + 1 : ℕ) : ℤ) : ℤ) = (-(k : ℤ)) - 1 := by
          push_cast; ring
        rw [hcast, sub_smul, one_smul]
        abel
      rw [heq]
      exact Reachable.sub_comp C ih
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos k
  · exact hneg k

/-! ## Finite and infinite pieces are reachable -/

/-- Every finite Weil divisor can be added to a reachable divisor,
    using section moves on horizontal primes and fibre-component moves
    on vertical primes. -/
public theorem reachable_add_finite
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace))
    (I : RRReachabilityInputs R)
    (d₀ : FormalArakelovDivisor Prime InfinitePlace)
    (f : Prime →₀ ℤ) (hd : Reachable R d₀) :
    Reachable R (d₀ + includeFinite Prime InfinitePlace f) := by
  revert d₀ hd
  induction f using Finsupp.induction with
  | zero =>
    intro d₀ hd
    have hz : includeFinite Prime InfinitePlace (0 : Prime →₀ ℤ) = 0 := rfl
    rw [hz, add_zero]
    exact hd
  | single_add a b f _ha _hb ih =>
    intro d₀ hd
    rw [includeFinite_add, ← add_assoc]
    apply ih
    rw [← zsmul_finitePrime a b]
    rcases Classical.em (I.IsHoriz a) with h | h
    · obtain ⟨S, hS⟩ := I.sectData a h
      rw [← hS]
      exact reachable_add_zsmul_sect R d₀ S hd b
    · obtain ⟨C, hC⟩ := I.compData a h
      rw [← hC]
      exact reachable_add_zsmul_comp R d₀ C hd b

/-- Every archimedean coefficient function can be added to a reachable
    divisor, using one infinite-fibre move per place (real coefficients
    need no sign split: `add_inf` takes any `r : ℝ`). -/
public theorem reachable_add_infinite
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace))
    (I : RRReachabilityInputs R)
    (d₀ : FormalArakelovDivisor Prime InfinitePlace)
    (r : InfinitePlace → ℝ) (hd : Reachable R d₀) :
    Reachable R (d₀ + includeInfinite Prime InfinitePlace r) := by
  have aux : ∀ s : Finset InfinitePlace, ∀ d₁ : FormalArakelovDivisor Prime InfinitePlace,
      Reachable R d₁ →
        Reachable R (d₁ + ∑ vv ∈ s, (I.infData vv).val.infFibre (r vv)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro d₁ hd₁
      simpa using hd₁
    | insert a s ha ih =>
      intro d₁ hd₁
      rw [Finset.sum_insert ha, ← add_assoc]
      exact ih _ (Reachable.add_inf (I.infData a).val (r a) hd₁)
  have hsum : (∑ vv ∈ Finset.univ, infiniteFibre Prime InfinitePlace vv (r vv))
      = ∑ vv ∈ Finset.univ, (I.infData vv).val.infFibre (r vv) :=
    Finset.sum_congr rfl (fun vv _ => congrFun (I.infData vv).property.symm (r vv))
  rw [includeInfinite_eq_sum_infFibre, hsum]
  exact aux Finset.univ d₀ hd

/-! ## The `hreach` hypothesis, discharged -/

/-- **Every Arakelov divisor is reachable.** From the decomposition into
    single-prime/single-place pieces (`formalArakelov_decompose_moves`)
    and the move data (`RRReachabilityInputs`), by induction on the
    piece list. This discharges the `hreach` hypothesis of
    `arithmetic_riemann_roch`. -/
public theorem reachable_of_inputs
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace))
    (I : RRReachabilityInputs R)
    (d : FormalArakelovDivisor Prime InfinitePlace) :
    Reachable R d := by
  obtain ⟨xs, hmem, hsum⟩ := formalArakelov_decompose_moves I.IsHoriz d
  have step : ∀ l : List (FormalArakelovDivisor Prime InfinitePlace),
      (∀ c ∈ l, decompHorizontal I.IsHoriz c ∨ decompVertical I.IsHoriz c
        ∨ decompInfinite c) →
      ∀ d₀ : FormalArakelovDivisor Prime InfinitePlace,
        Reachable R d₀ → Reachable R (d₀ + l.sum) := by
    intro l
    induction l with
    | nil =>
      intro _ d₀ hd
      simpa using hd
    | cons c l ih =>
      intro h d₀ hd
      have hc := h c List.mem_cons_self
      have hl : ∀ c' ∈ l, decompHorizontal I.IsHoriz c'
          ∨ decompVertical I.IsHoriz c' ∨ decompInfinite c' :=
        fun c' hc' => h c' (List.mem_cons_of_mem c hc')
      have hrw : d₀ + (c :: l).sum = (d₀ + c) + l.sum := by
        rw [List.sum_cons, add_assoc]
      rw [hrw]
      apply ih hl
      rcases hc with h | h | h
      · obtain ⟨h2, -⟩ := h
        have hc_eq : c = includeFinite Prime InfinitePlace c.1 := by
          obtain ⟨f, r⟩ := c
          have h2' : r = 0 := h2
          subst h2'
          rfl
        rw [hc_eq]
        exact reachable_add_finite R I d₀ c.1 hd
      · obtain ⟨h2, -⟩ := h
        have hc_eq : c = includeFinite Prime InfinitePlace c.1 := by
          obtain ⟨f, r⟩ := c
          have h2' : r = 0 := h2
          subst h2'
          rfl
        rw [hc_eq]
        exact reachable_add_finite R I d₀ c.1 hd
      · have hc_eq : c = includeInfinite Prime InfinitePlace c.2 := by
          obtain ⟨f, r⟩ := c
          have h1' : f = 0 := h
          subst h1'
          rfl
        rw [hc_eq]
        exact reachable_add_infinite R I d₀ c.2 hd
  have h0 := step xs hmem 0 Reachable.zero
  rw [hsum] at h0
  simpa using h0

/-- Faltings' Theorem 3 (arithmetic Riemann–Roch), with the `hreach`
    hypothesis discharged: from the explicit geometric inputs
    (`RRReachabilityInputs`) every Arakelov divisor is reachable, so the
    defect vanishes everywhere. -/
public theorem arithmetic_riemann_roch_of_inputs
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace))
    (I : RRReachabilityInputs R)
    (d : FormalArakelovDivisor Prime InfinitePlace) :
    R.chi d = 1 / 2 * R.ipair d (d - R.omega) + R.chiO := by
  have h := defect_reachable R d (reachable_of_inputs R I d)
  simp only [defect] at h
  linarith

/-! ## Discharging the inputs from the bridge files -/

/-- Build the reachability inputs from the geometric bridges:
    `SectionGeometricInput` (Theorem 1(iii) + residue + §2) gives the
    section moves; `FibreComponentDataInput` (curve RR + adjunction) gives
    the fibre-component moves. -/
public def RRReachabilityInputs.ofGeometric
    (R : RRData.{max u v} (FormalArakelovDivisor Prime InfinitePlace))
    (IsHoriz : Prime → Prop)
    (sectIn : ∀ p : Prime, IsHoriz p → SectionGeometricInput R)
    (sect_eq : ∀ p : Prime, ∀ _h : IsHoriz p,
      (sectIn p _h).sect = finitePrime Prime InfinitePlace p)
    (compIn : ∀ p : Prime, ¬ IsHoriz p → FibreComponentDataInput R)
    (comp_eq : ∀ p : Prime, ∀ _h : ¬ IsHoriz p,
      (compIn p _h).toFibreComponentGeometry.comp
        = finitePrime Prime InfinitePlace p)
    (infIn : ∀ _vv : InfinitePlace, InfFibreMoveData R)
    (inf_eq : ∀ vv : InfinitePlace,
      (infIn vv).infFibre = infiniteFibre Prime InfinitePlace vv) :
    RRReachabilityInputs R where
  IsHoriz := IsHoriz
  sectData := fun p h => ⟨sectionMoveData_of_geometricInput R (sectIn p h), sect_eq p h⟩
  compData := fun p h => ⟨FibreComponentData.ofInput R (compIn p h), comp_eq p h⟩
  infData := fun vv => ⟨infIn vv, inf_eq vv⟩

/-! ## The fibre-multiple move, derived -/

/-- Defect invariance under integer multiples of a fibre component. -/
public theorem defect_add_zsmul_comp {D : Type w} [AddCommGroup D]
    (R : RRData.{w} D) (C : FibreComponentData R) (d : D) (n : ℤ) :
    defect R (d + n • C.comp) = defect R d := by
  have hpos : ∀ k : ℕ, defect R (d + (k : ℤ) • C.comp) = defect R d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : d + ((k + 1 : ℕ) : ℤ) • C.comp
          = (d + (k : ℤ) • C.comp) + C.comp := by
        have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hcast, add_smul, one_smul]
        abel
      rw [heq, defect_invariant_comp R C _, ih]
  have hneg : ∀ k : ℕ, defect R (d + (-(k : ℤ)) • C.comp) = defect R d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : d + (-((k + 1 : ℕ) : ℤ)) • C.comp
          = (d + (-(k : ℤ)) • C.comp) - C.comp := by
        have hcast : (-((k + 1 : ℕ) : ℤ) : ℤ) = (-(k : ℤ)) - 1 := by
          push_cast; ring
        rw [hcast, sub_smul, one_smul]
        abel
      rw [heq, defect_invariant_comp_inv R C _, ih]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos k
  · exact hneg k

/-- Defect invariance under integer multiples of a sum of components. -/
public theorem defect_add_sum_zsmul_comp {D : Type w} [AddCommGroup D]
    (R : RRData.{w} D) (l : List (FibreComponentData R)) (d : D) (n : ℤ) :
    defect R (d + (l.map fun C => n • C.comp).sum) = defect R d := by
  revert d
  induction l with
  | nil => intro d; simp
  | cons C l ih =>
    intro d
    rw [List.map_cons, List.sum_cons, ← add_assoc, ih,
      defect_add_zsmul_comp R C d n]

/-- The paper's fibre-multiple move ("easy to check (Riemann-Roch for
    curves)", §4 p. 405) is redundant given the component moves: a full
    fibre is a sum of its components, and defect invariance under each
    component (both directions) yields the `FibreMoveData.match_fibre`
    law for integer multiples of the fibre. -/
public def FibreMoveData.ofComponents {D : Type w} [AddCommGroup D]
    (R : RRData.{w} D) (l : List (FibreComponentData R)) :
    FibreMoveData R where
  fibre := (l.map fun C => C.comp).sum
  match_fibre := by
    intro d n
    have hsmul : n • (l.map fun C => C.comp).sum
        = (l.map fun C => n • C.comp).sum := by
      induction l with
      | nil => simp
      | cons C l ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih]
    have hdef : defect R (d + n • (l.map fun C => C.comp).sum)
        = defect R d := by
      rw [hsmul]
      exact defect_add_sum_zsmul_comp R l d n
    simp only [defect] at hdef
    linarith

/-! ## The infinite move from Theorem 1(ii) -/

attribute [local instance] Classical.propDecidable

/-- The archimedean scaling law (Theorem 1(ii), logarithmic form;
    `InfiniteMoveArchimedean.lean`) yields infinite-fibre move data when
    `R` realizes the §2 infinite-fibre extension pairing. This is the
    precise geometric content of the infinite move. -/
public def infFibreMoveData_of_scalingLaw
    {K : Type*} [Field K] [NumberField K] {Prime : Type*} [DecidableEq Prime]
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (chi : FormalArakelovDivisor Prime (NumberField.InfinitePlace K) → ℝ)
    (R : RRData (FormalArakelovDivisor Prime (NumberField.InfinitePlace K)))
    (hpair : ∀ d e : FormalArakelovDivisor Prime (NumberField.InfinitePlace K),
      R.ipair d e
        = (arakelovInfinityExtension (Prime := Prime) (K := K) finiteI degree).pair d e)
    (hchi : ∀ d, R.chi d = chi d)
    (homega : R.omega = omega)
    (L : ArchimedeanScalingLaw (Prime := Prime) (K := K) finiteI degree omega chi)
    (v : NumberField.InfinitePlace K) :
    { M : InfFibreMoveData R //
        M.infFibre = infiniteFibre Prime (NumberField.InfinitePlace K) v } := by
  have hmatch : ∀ d : FormalArakelovDivisor Prime (NumberField.InfinitePlace K),
      ∀ r : ℝ,
      R.chi (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r) - R.chi d
      = 1 / 2 * (R.ipair (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r)
          (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r - R.omega)
        - R.ipair d (d - R.omega)) := by
    intro d r
    have h := scalingLaw_gives_match (Prime := Prime) (K := K)
      finiteI degree omega chi L d v r
    rw [singleInfFibre_eq_infiniteFibre] at h
    have h2 : chi (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r) - chi d
        = 1 / 2 * ((arakelovInfinityExtension finiteI degree).pair
            (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r)
            (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r - omega)
          - (arakelovInfinityExtension finiteI degree).pair d (d - omega)) := by
      simpa using h
    calc R.chi (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r) - R.chi d
        = chi (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r) - chi d := by
          rw [hchi, hchi]
      _ = 1 / 2 * ((arakelovInfinityExtension finiteI degree).pair
            (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r)
            (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r - omega)
          - (arakelovInfinityExtension finiteI degree).pair d (d - omega)) := h2
      _ = 1 / 2 * (R.ipair (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r)
            (d + infiniteFibre Prime (NumberField.InfinitePlace K) v r - R.omega)
          - R.ipair d (d - R.omega)) := by
          rw [← hpair, ← hpair, ← homega]
  exact ⟨⟨infiniteFibre Prime (NumberField.InfinitePlace K) v, hmatch⟩, rfl⟩

end ArithCoh.Faltings.Calculus
