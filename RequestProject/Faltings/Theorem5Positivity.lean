import RequestProject.Faltings.RRToHodgeCanonical

/-!
# Faltings 1984, Theorem 5: positivity of the canonical self-intersection

**Theorem 5** (Faltings 1984, p. 410). Assume `g > 1` and `p : X → B` is a
semi-stable curve. Then:
(a) `(ω_X, ω_X) > 0`.
(b) For `D` effective, `(ω_X, D) ≥ (ω_X, ω_X)/(4g(g-1)) · deg(D)`.

**Proof strategy** (from the paper):
- For (b): it suffices to treat irreducible `D`. If `D` is a fibre component,
  the genus formula gives `(ω_X, D) ≥ 0` (there are no exceptional curves of
  the first kind on `X`). Otherwise, after extending base fields, `D = s(B)`
  is the image of a section. Adjunction gives `(D,D) = -(D,ω_X)`. Since
  `(2g-2)D - ω_X` has degree `0`, Hodge (Theorem 4) gives
  `((2g-2)D - ω_X)² ≤ 0`. Expanding yields (b).
- For (a): by the Corollary to Theorem 3 (Riemann-Roch), if `(L,L) > 0` and
  `deg(L) > 0` then some positive multiple of `L` is linearly equivalent to
  an effective divisor. Apply with `L = ω_X + rF` (F a fibre): (b) gives
  `(ω_X, ω_X + rF) ≥ (ω_X,ω_X)/(2g)`. Letting `r → r₀⁺`, where `r₀` is the
  threshold with `(ω_X + r₀F)² = 0`, gives `(ω_X,ω_X)/2 ≥ (ω_X,ω_X)/(2g)`,
  hence `(ω_X,ω_X) ≥ 0` since `g > 1`.

**What is proved here**:
- `theorem5b_section`: (b) for a section, by rearranging
  `canonical_section_bound_of_hodge`.
- `theorem5b_of_decomp`: (b) for effective divisors, from explicit
  section/fibre-component decomposition data.
- `theorem5a`: `(ω_X, ω_X) ≥ 0`, from (b) for effective divisors, the RR
  effectivity corollary, and fibre intersection data.

**Gaps / hypotheses** (geometric inputs, not proved here):
- `hodgeNeg`: Hodge negativity for `(2g-2)s - ω_X` (needs the theta-height
  producer for this specific divisor; cf. `RRToHodgeCanonical`).
- `adjunction`: from `SectionMoveBridge` (needs the residue isomorphism).
- `hcomp_nonneg`: `(ω_X, C) ≥ 0` for fibre components (genus formula; no
  exceptional curves).
- The base-change reduction of horizontal divisors to sections (packaged in
  `EffectiveDecomp`).
- `hRREff`: the effectivity corollary to Theorem 3 (Minkowski; needs
  Theorems 1 and 2).
- **Strict positivity**: `theorem5a` gives `(ω_X,ω_X) ≥ 0`, which is exactly
  what Faltings' argument yields (the paper's proof concludes "(ω_X,ω_X) is
  non-negative", p. 410). The strict `> 0` for g > 1 is
  `theorem5a_strict_of_big`, via `omega_nonvanishing_of_genus_gt_one`,
  modulo the `CanonicalBigness` hypothesis below.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- **Bigness of the relative dualizing sheaf** (Faltings 1984, Theorem 5(a),
    strict form).

    For a semi-stable family `p : X → B` of curves of genus `g > 1`, the
    relative dualizing sheaf `ω_{X/B}` is **big**: it is relatively ample
    over the stable locus (Mumford; this is the projectivity of the moduli
    space `M̄_g`). In Arakelov intersection terms, bigness is the existence
    of a positive constant `c > 0`, *independent of* `(ω,ω)`, such that

    `(ω, E) ≥ c · (E, F) = c · deg(E)`

    for every effective divisor `E` (here `F` is a fibre, so `(E,F)=deg E`).

    **Why this is an independent hypothesis.** Bigness cannot be derived
    from Theorems 1–4 in the abstract `AdditiveIntersection` setting:
    - Theorem 4 (Hodge index) controls only divisors of degree 0
      (`(D,F) = 0`), giving negativity `((2g-2)s - ω)² ≤ 0`. It says
      nothing about the slope `(ω,E)/deg(E)` for effective `E`.
    - Theorem 5(b) gives `(ω,E) ≥ (ω,ω)/(4g(g-1)) · deg(E)`, but the
      constant `(ω,ω)/(4g(g-1))` degenerates to 0 exactly when `(ω,ω)=0`,
      which is the case to be ruled out. A uniform positive `c`
      independent of `(ω,ω)` is genuinely new information.
    - Theorem 3 (Riemann–Roch) gives effectivity of multiples, not a
      uniform intersection lower bound.

    The constant `c` comes from geometry: write `m·ω = A + E'` with `A`
    relatively ample and `E'` effective (Kodaira's lemma for big
    divisors); then `(ω,E) = (1/m)(A,E) + (1/m)(E',E) ≥ (1/m)(A,E)`, and
    relative ampleness gives `(A,E) ≥ c'·deg(E)` uniformly. -/
structure CanonicalBigness (I : AdditiveIntersection D) (omega F : D)
    (Effective : D → Prop) where
  c : ℝ
  hc_pos : 0 < c
  hbound : ∀ E : D, Effective E → c * I.pair E F ≤ I.pair omega E

/-- The intersection pairing in the right argument, as an additive monoid hom. -/
def t5PairRight (I : AdditiveIntersection D) (a : D) : D →+ ℝ where
  toFun := fun b => I.pair a b
  map_zero' := I.zero_right a
  map_add' := fun b c => I.add_right a b c

/-- The intersection pairing in the left argument, as an additive monoid hom. -/
def t5PairLeft (I : AdditiveIntersection D) (b : D) : D →+ ℝ where
  toFun := fun a => I.pair a b
  map_zero' := I.zero_left b
  map_add' := fun a c => I.add_left a c b

/-- Distribute the pairing over a finite sum (right argument). -/
theorem t5_pair_sum_right (I : AdditiveIntersection D) (a : D)
    {ι : Type*} (t : Finset ι) (s : ι → D) :
    I.pair a (∑ i ∈ t, s i) = ∑ i ∈ t, I.pair a (s i) :=
  map_sum (t5PairRight I a) s t

/-- Distribute the pairing over a finite sum (left argument). -/
theorem t5_pair_sum_left (I : AdditiveIntersection D)
    {ι : Type*} (t : Finset ι) (s : ι → D) (b : D) :
    I.pair (∑ i ∈ t, s i) b = ∑ i ∈ t, I.pair (s i) b :=
  map_sum (t5PairLeft I b) s t

/-- Data for a horizontal section in Theorem 5 (Faltings 1984, p. 410).
    `s` is the image `s(B)` of a section; `m = g - 1` with `g > 1`. -/
structure SectionData5 (I : AdditiveIntersection D) (omega F : D) (m : ℕ) where
  s : D
  adjunction : I.pair s s + I.pair s omega = 0
  hodgeNeg : I.pair ((2*m) • s - omega) ((2*m) • s - omega) ≤ 0
  degOne : I.pair s F = 1

/-- Theorem 5(b) for a section: `(ω,s) ≥ (ω,ω)/(4g(g-1))` with `g = m+1`.
    This rearranges `canonical_section_bound_of_hodge`. -/
theorem theorem5b_section
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    (S : SectionData5 I omega F m) :
    I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) ≤ I.pair omega S.s := by
  have hbound :=
    canonical_section_bound_of_hodge I omega S.s m hm S.adjunction S.hodgeNeg
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hK : (0:ℝ) < 4 * (m:ℝ) * ((m:ℝ)+1) := by positivity
  rw [div_le_iff₀ hK]
  calc I.pair omega omega
      ≤ 4 * (m:ℝ) * ((m:ℝ)+1) * I.pair omega S.s := hbound
    _ = I.pair omega S.s * (4 * (m:ℝ) * ((m:ℝ)+1)) := mul_comm _ _

/-- Decomposition of an effective divisor into sections and fibre components,
    after the base-change reduction (Faltings 1984, p. 410).
    Sections have degree 1; fibre components have degree 0 and
    `(ω, C) ≥ 0` (genus formula, no exceptional curves).
    Base-change compatibility of intersection numbers is part of the
    geometric input packaged here. -/
structure EffectiveDecomp (I : AdditiveIntersection D) (omega F : D) (m : ℕ)
    (E : D) where
  nSec : ℕ
  secs : Fin nSec → SectionData5 I omega F m
  nFib : ℕ
  comps : Fin nFib → D
  hcomp_nonneg : ∀ j, 0 ≤ I.pair omega (comps j)
  hcomp_vert : ∀ j, I.pair (comps j) F = 0
  hdecomp : E = (∑ i, (secs i).s) + (∑ j, comps j)

/-- Theorem 5(b) for effective divisors, from the decomposition:
    `(ω,E) ≥ (ω,ω)/(4g(g-1)) · (E,F)`. -/
theorem theorem5b_of_decomp
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    (E : D) (dec : EffectiveDecomp I omega F m E) :
    I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * I.pair E F
      ≤ I.pair omega E := by
  -- Destructure to avoid motive issues when rewriting E
  obtain ⟨nSec, secs, nFib, comps, hcomp_nonneg, hcomp_vert, hdecomp⟩ := dec
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  -- (E, F) = nSec
  have hEF : I.pair E F = (nSec : ℝ) := by
    rw [hdecomp, I.add_left,
      t5_pair_sum_left I Finset.univ (fun i => (secs i).s) F,
      t5_pair_sum_left I Finset.univ (fun j => comps j) F]
    have h1 : (∑ i : Fin nSec, I.pair ((secs i).s) F) = (nSec : ℝ) := by
      calc (∑ i : Fin nSec, I.pair ((secs i).s) F)
          = ∑ i : Fin nSec, (1:ℝ) :=
            Finset.sum_congr rfl (fun i _ => (secs i).degOne)
        _ = (nSec : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have h2 : (∑ j : Fin nFib, I.pair (comps j) F) = 0 := by
      calc (∑ j : Fin nFib, I.pair (comps j) F)
          = ∑ j : Fin nFib, (0:ℝ) :=
            Finset.sum_congr rfl (fun j _ => hcomp_vert j)
        _ = 0 := Finset.sum_const_zero
    rw [h1, h2, add_zero]
  -- (ω, E) = Σᵢ(ω,sᵢ) + Σⱼ(ω,Cⱼ)
  have hOE : I.pair omega E
      = (∑ i : Fin nSec, I.pair omega ((secs i).s))
        + (∑ j : Fin nFib, I.pair omega (comps j)) := by
    rw [hdecomp, I.add_right,
      t5_pair_sum_right I omega Finset.univ (fun i => (secs i).s),
      t5_pair_sum_right I omega Finset.univ (fun j => comps j)]
  -- each section satisfies the bound
  have hsec : ∀ i : Fin nSec,
      I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1))
        ≤ I.pair omega ((secs i).s) :=
    fun i => theorem5b_section I omega F m hm (secs i)
  have hsum_sec : (nSec : ℝ)
        * (I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)))
      ≤ ∑ i : Fin nSec, I.pair omega ((secs i).s) := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin nSec =>
        I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)))
      (g := fun i => I.pair omega ((secs i).s))
      (fun i _ => hsec i)
    have heq : (∑ _i : Fin nSec,
          I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)))
        = (nSec : ℝ)
          * (I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [heq] at h
    exact h
  have hsum_fib : (0:ℝ)
      ≤ ∑ j : Fin nFib, I.pair omega (comps j) :=
    Finset.sum_nonneg (fun j _ => hcomp_nonneg j)
  rw [hOE, hEF]
  calc I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * (nSec : ℝ)
      = (nSec : ℝ)
        * (I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1))) := mul_comm _ _
    _ ≤ (∑ i : Fin nSec, I.pair omega ((secs i).s))
        + (∑ j : Fin nFib, I.pair omega (comps j)) := by
        linarith [hsum_sec, hsum_fib]

/-- Faltings 1984, Theorem 5(a): `(ω_X, ω_X) ≥ 0` for `g = m+1 > 1` semi-stable.
    From Theorem 5(b) for effective divisors, the effectivity corollary to
    Theorem 3 (Riemann-Roch), and fibre intersection data.
    The `hRREff` hypothesis is the Corollary to Theorem 3 (p. 407): if
    `(L,L) > 0` and `deg(L) > 0`, some positive multiple of `L` has the same
    intersection numbers against `ω` and `F` as an effective divisor
    (linear-equivalence invariance of the Arakelov pairing).
    Note: the paper states `(ω_X,ω_X) > 0`; the argument yields `≥ 0`. -/
theorem theorem5a
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    [SMul ℝ D]
    (hbilin : ∀ (r : ℝ) (x y : D), I.pair x (r • y) = r * I.pair x y)
    (hFF : I.pair F F = 0)
    (homegaF : I.pair omega F = 2 * (m:ℝ))
    (Effective : D → Prop)
    (hEffBound : ∀ E : D, Effective E →
      I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * I.pair E F
        ≤ I.pair omega E)
    (hRREff : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
      ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
        I.pair omega E = k * I.pair omega L ∧ I.pair E F = k * I.pair L F) :
    0 ≤ I.pair omega omega := by
  by_contra hneg
  push_neg at hneg
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmRne : (m:ℝ) ≠ 0 := ne_of_gt hmR
  have hm1pos : (0:ℝ) < (m:ℝ) + 1 := by linarith
  have hm1ne : ((m:ℝ) + 1) ≠ 0 := ne_of_gt hm1pos
  -- left bilinearity from right bilinearity + symmetry
  have hbilin_left : ∀ (r : ℝ) (x y : D),
      I.pair (r • x) y = r * I.pair x y := by
    intro r x y
    rw [I.symm (r • x) y, hbilin r y x, I.symm y x]
  -- Key: for all ε > 0, c/(2(m+1)) ≤ c/2 + ε*(2m)
  have key : ∀ ε : ℝ, 0 < ε →
      I.pair omega omega / (2 * ((m:ℝ)+1))
        ≤ I.pair omega omega / 2 + ε * (2 * (m:ℝ)) := by
    intro ε hε
    set r := -(I.pair omega omega)/(4*(m:ℝ)) + ε with hr_def
    -- (L, L) expansion, L = omega + r • F
    have hLL_expand : I.pair (omega + r • F) (omega + r • F)
        = I.pair omega omega + 4 * (m:ℝ) * r := by
      have e1 : I.pair (omega + r • F) (omega + r • F)
          = I.pair omega omega + I.pair omega (r • F)
            + (I.pair (r • F) omega + I.pair (r • F) (r • F)) := by
        rw [I.add_left, I.add_right, I.add_right]
      rw [e1, hbilin r omega F, hbilin_left r F omega,
        hbilin_left r F (r • F), hbilin r F F, hFF,
        I.symm F omega, homegaF]
      ring
    have hLL : 0 < I.pair (omega + r • F) (omega + r • F) := by
      rw [hLL_expand]
      have hrr : I.pair omega omega + 4 * (m:ℝ) * r = 4 * (m:ℝ) * ε := by
        rw [hr_def]
        field_simp
        ring
      rw [hrr]
      positivity
    have hLF_eq : I.pair (omega + r • F) F = 2 * (m:ℝ) := by
      rw [I.add_left, hbilin_left r F F, hFF, homegaF]
      ring
    have hLF : 0 < I.pair (omega + r • F) F := by
      rw [hLF_eq]; linarith
    have hOL_eq : I.pair omega (omega + r • F)
        = I.pair omega omega + r * (2 * (m:ℝ)) := by
      rw [I.add_right, hbilin r omega F, homegaF]
    obtain ⟨k, hk, E, hEff, hE1, hE2⟩ :=
      hRREff (omega + r • F) hLL hLF
    have hEF_eq : I.pair E F = k * (2 * (m:ℝ)) := by
      rw [hE2, hLF_eq]
    have hOE_eq : I.pair omega E
        = k * (I.pair omega omega + r * (2 * (m:ℝ))) := by
      rw [hE1, hOL_eq]
    have hB := hEffBound E hEff
    rw [hEF_eq, hOE_eq] at hB
    -- hB : c/(4m(m+1)) * (k*(2m)) ≤ k*(c + r*(2m)); divide by k
    have hdiv : I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * (2 * (m:ℝ))
        ≤ I.pair omega omega + r * (2 * (m:ℝ)) := by
      have hX : I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * (k * (2 * (m:ℝ)))
          = k * (I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * (2 * (m:ℝ))) := by
        ring
      rw [hX] at hB
      -- hB : k * X ≤ k * Y with 0 < k; cancel k
      by_contra hlt
      push_neg at hlt
      have hlt' := mul_lt_mul_of_pos_left hlt hk
      linarith
    have hLHS : I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * (2 * (m:ℝ))
        = I.pair omega omega / (2 * ((m:ℝ)+1)) := by
      field_simp
      ring
    rw [hLHS] at hdiv
    have hrw : I.pair omega omega + r * (2 * (m:ℝ))
        = I.pair omega omega / 2 + ε * (2 * (m:ℝ)) := by
      rw [hr_def]
      field_simp
      ring
    rw [hrw] at hdiv
    linarith
  -- ε-lemma: c/(2(m+1)) ≤ c/2
  have hlim : I.pair omega omega / (2 * ((m:ℝ)+1))
      ≤ I.pair omega omega / 2 := by
    by_contra hlt
    push_neg at hlt
    have hδpos : (0:ℝ)
        < I.pair omega omega / (2 * ((m:ℝ)+1)) - I.pair omega omega / 2 := by
      linarith
    have hε₀pos : (0:ℝ)
        < (I.pair omega omega / (2 * ((m:ℝ)+1)) - I.pair omega omega / 2)
          / (4 * (m:ℝ)) := by
      positivity
    have hkey := key _ hε₀pos
    have hεm : (I.pair omega omega / (2 * ((m:ℝ)+1)) - I.pair omega omega / 2)
          / (4 * (m:ℝ)) * (2 * (m:ℝ))
        = (I.pair omega omega / (2 * ((m:ℝ)+1)) - I.pair omega omega / 2) / 2 := by
      field_simp
      ring
    rw [hεm] at hkey
    linarith
  -- c < 0 forces c/(2(m+1)) > c/2, contradiction
  have hfracpos : (0:ℝ) < (m:ℝ) / (2 * ((m:ℝ)+1)) := by positivity
  have hmulneg : I.pair omega omega * ((m:ℝ) / (2 * ((m:ℝ)+1))) < 0 :=
    mul_neg_of_neg_of_pos hneg hfracpos
  have hfactor : I.pair omega omega / 2 - I.pair omega omega / (2 * ((m:ℝ)+1))
      = I.pair omega omega * ((m:ℝ) / (2 * ((m:ℝ)+1))) := by
    field_simp
    ring
  linarith

/-- Theorem 5a (strict form): For g > 1, (ω,ω) > 0.
    The non-strict version gives 0 ≤ (ω,ω). The strict inequality
    follows once the vanishing (ω,ω) = 0 is ruled out, which holds
    for g > 1 (for g = 1, Theorem 7a gives (ω,ω) = 0). -/
theorem theorem5a_strict
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    [SMul ℝ D]
    (hbilin : ∀ (r : ℝ) (x y : D), I.pair x (r • y) = r * I.pair x y)
    (hFF : I.pair F F = 0)
    (homegaF : I.pair omega F = 2 * (m:ℝ))
    (Effective : D → Prop)
    (hEffBound : ∀ E : D, Effective E →
      I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * I.pair E F
        ≤ I.pair omega E)
    (hRREff : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
      ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
        I.pair omega E = k * I.pair omega L ∧ I.pair E F = k * I.pair L F)
    (hne : I.pair omega omega ≠ 0) :
    0 < I.pair omega omega := by
  have hnonneg := theorem5a I omega F m hm hbilin hFF homegaF
    Effective hEffBound hRREff
  rcases lt_or_gt_of_ne hne with h | h
  · linarith
  · exact h

/-- Non-vanishing of (ω,ω) for g > 1.

    If (ω,ω) = 0 with m = g-1 > 0, we derive a contradiction from the
    bigness of ω. The `CanonicalBigness` hypothesis gives a constant c > 0,
    independent of (ω,ω), with (ω,E) ≥ c·(E,F) for every effective E.
    (The numerical 5b constant (ω,ω)/(4m(m+1)) cannot serve here: it
    degenerates exactly when (ω,ω) = 0.)

    Proof: for every r > 0, L_r = ω + rF satisfies (L_r,L_r) = 4mr > 0
    and (L_r,F) = 2m > 0, so the RR effectivity corollary `hRREff`
    produces k_r > 0 and effective E_r with (ω,E_r) = 2k_r·m·r and
    (E_r,F) = 2k_r·m. Bigness then forces r ≥ c for every r > 0,
    whence c ≤ 0 — contrary to c > 0. -/
theorem omega_nonvanishing_of_genus_gt_one
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    [SMul ℝ D]
    (hbilin : ∀ (r : ℝ) (x y : D), I.pair x (r • y) = r * I.pair x y)
    (hFF : I.pair F F = 0)
    (homegaF : I.pair omega F = 2 * (m:ℝ))
    (Effective : D → Prop)
    (hRREff : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
      ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
        I.pair omega E = k * I.pair omega L ∧ I.pair E F = k * I.pair L F)
    (hBig : CanonicalBigness I omega F Effective) :
    I.pair omega omega ≠ 0 := by
  obtain ⟨c, hc_pos, hbig⟩ := hBig
  intro hvan
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hbilin_left : ∀ (r : ℝ) (x y : D),
      I.pair (r • x) y = r * I.pair x y := by
    intro r x y
    rw [I.symm (r • x) y, hbilin r y x, I.symm y x]
  -- Every r > 0 satisfies c ≤ r; letting r → 0⁺ forces c ≤ 0.
  have key : ∀ r : ℝ, 0 < r → c ≤ r := by
    intro r hr
    have hLL : 0 < I.pair (omega + r • F) (omega + r • F) := by
      have hLL_expand : I.pair (omega + r • F) (omega + r • F)
          = I.pair omega omega + 4 * (m:ℝ) * r := by
        have e1 : I.pair (omega + r • F) (omega + r • F)
            = I.pair omega omega + I.pair omega (r • F)
              + (I.pair (r • F) omega + I.pair (r • F) (r • F)) := by
          rw [I.add_left, I.add_right, I.add_right]
        rw [e1, hbilin r omega F, hbilin_left r F omega,
          hbilin_left r F (r • F), hbilin r F F, hFF,
          I.symm F omega, homegaF]
        ring
      rw [hLL_expand, hvan, zero_add]
      positivity
    have hLF_eq : I.pair (omega + r • F) F = 2 * (m:ℝ) := by
      rw [I.add_left, hbilin_left r F F, hFF, homegaF]
      ring
    have hLF : 0 < I.pair (omega + r • F) F := by
      rw [hLF_eq]; linarith
    obtain ⟨k, hk, E, hEff, hE1, hE2⟩ :=
      hRREff (omega + r • F) hLL hLF
    have hOL : I.pair omega (omega + r • F) = 2 * (m:ℝ) * r := by
      have h1 : I.pair omega (omega + r • F)
          = I.pair omega omega + r * (2 * (m:ℝ)) := by
        rw [I.add_right, hbilin r omega F, homegaF]
      rw [h1, hvan]
      ring
    have hbigE := hbig E hEff
    rw [hE1, hOL, hE2, hLF_eq] at hbigE
    -- hbigE : c * (k * (2 * ↑m)) ≤ k * (2 * ↑m * r)
    have hXpos : (0:ℝ) < k * (2 * (m:ℝ)) := mul_pos hk (by linarith)
    have hXr : k * (2 * (m:ℝ) * r) = r * (k * (2 * (m:ℝ))) := by ring
    rw [hXr] at hbigE
    -- hbigE : c * X ≤ r * X with X > 0; cancel X.
    by_contra hlt
    push_neg at hlt
    have hltX := mul_lt_mul_of_pos_right hlt hXpos
    linarith
  have h := key (c / 2) (by linarith)
  linarith

/-- Theorem 5a (strict): for g > 1, (ω,ω) > 0, modulo bigness.

    Combines the non-strict `theorem5a` (which rules out (ω,ω) < 0,
    exactly Faltings' argument) with `omega_nonvanishing_of_genus_gt_one`
    (which rules out (ω,ω) = 0). The `CanonicalBigness` hypothesis is the
    geometric input: ω_{X/B} is big for semi-stable families of genus > 1
    (relatively ample over the stable locus). See `CanonicalBigness` for
    why this is independent of Theorems 1–4. -/
theorem theorem5a_strict_of_big
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    [SMul ℝ D]
    (hbilin : ∀ (r : ℝ) (x y : D), I.pair x (r • y) = r * I.pair x y)
    (hFF : I.pair F F = 0)
    (homegaF : I.pair omega F = 2 * (m:ℝ))
    (Effective : D → Prop)
    (hEffBound : ∀ E : D, Effective E →
      I.pair omega omega / (4 * (m:ℝ) * ((m:ℝ)+1)) * I.pair E F
        ≤ I.pair omega E)
    (hRREff : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
      ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
        I.pair omega E = k * I.pair omega L ∧ I.pair E F = k * I.pair L F)
    (hBig : CanonicalBigness I omega F Effective) :
    0 < I.pair omega omega := by
  have hne := omega_nonvanishing_of_genus_gt_one I omega F m hm hbilin hFF homegaF
    Effective hRREff hBig
  exact theorem5a_strict I omega F m hm hbilin hFF homegaF Effective hEffBound hRREff hne

end ArithCoh.Faltings
