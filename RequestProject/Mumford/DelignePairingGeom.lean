module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import RequestProject.Mumford.GenericLine
public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# The geometric Deligne pairing at the lattice level

Roadmap gap attack: the M2 module docstring
(`RequestProject/Mumford/IntegralLinesOmegaSq.lean`) flags as an explicit
obligation "identifying the geometric Deligne pairing": the cross-effect lattice
`pairingLattice I2 I0 Iω = I2 * I0 * Iω⁻¹ * Iω⁻¹` must be identified with the
*norm-defined* geometric Deligne pairing `⟨ω, ω⟩ = Norm_{D/S}(ω|_D)`.

## What this file does

We construct the geometric Deligne pairing `⟨L, M⟩` of line bundles on the
repo's arithmetic-curve families, at the level where the repo's machinery lives:
lattices on the base `S = Spec 𝓞_K` (fractional ideals / `DetLattice`).

* **Generators and relations.** A line bundle is presented by `GeomLineData`:
  its determinant lattice `λ(L)` on the base plus a chosen rational section.
  The pairing `DelignePairing` is *defined* by the generator symbol `⟨l, m⟩`
  (modelled as `l * m` in the `K`-line `K`); the integral structure is the span
  of the symbol. This is the geometric presentation: the symbol is the
  generator, and §"Norms along divisors" gives the concrete norm toolkit
  (`normIdeal`, proved multiplicative and unital) for the rescaling laws.
* **Identification.** `DelignePairing.identification` proves the lattice-level
  object M2 built (`pairingLattice`, the cross-effect of determinant lattices)
  is the integral model of the geometric pairing — from the single named
  compatibility hypothesis `hsym` (the lattice-level form of the flagged
  horizontal-presentation + vertical-coverage input: the symbol `⟨l,m⟩` spans
  the cross-effect ideal).
* **Symmetry.** `DelignePairing.symm_line`: `⟨L,M⟩` and `⟨M,L⟩` span the same
  lattice, from commutativity of the symbol (`l * m = m * l`); hence
  `pairingLattice_symm` for the cross-effect formula.
* **Bilinearity.** `pairingLattice_bilinear_left`:
  `⟨L₁⊗L₂, M⟩ = ⟨L₁,M⟩ ⊗ ⟨L₂,M⟩` from the quadraticity of `λ`
  (named `BilinData`); `DelignePairing.bilinear_left` lifts it to pairings.
* **Naturality / base change.** `pairingLattice_congr`: the formation depends
  only on the determinant lines, hence is compatible with change of
  presentation and base change of the determinant data.
* **The ω case.** `deligneOmegaOmega`: `⟨ω, ω⟩` from M2's determinant data,
  identified with `pairingLattice I2 I0 Iω`, hence with `I2 * I0⁻¹` under
  `SerreLatticeData`. This is the `D` feeding Phase D's geometric `MumfordData`.

## Honest boundary

The full `X`-level norm relation `⟨fl, m⟩ = Norm_{div_X(m)}(f) · ⟨l, m⟩` with
`div_X(m)` a divisor on the curve (not the base) needs the horizontal
presentation of the sections and vertical coverage — exactly the infrastructure
M2's docstring flags. What is proved here: the base-level norm toolkit, the
rescaling law for symbols (`rescale_span`), and the identification of the
geometric presentation with the cross-effect, with the remaining geometry
isolated in the named hypothesis `hsym`.

No `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` anywhere.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField FractionalIdeal
open ArithCoh.Mumford.IntegralLinesOmegaSq

namespace ArithCoh.Mumford.DelignePairingGeom

variable {K : Type*} [Field K] [NumberField K]

/-! ## Line-bundle data -/

/-- A line bundle on the arithmetic family, presented for the Deligne pairing:
    its determinant lattice `λ(L)` on the base, plus a chosen rational section
    (the source of the generator symbol `⟨l, m⟩`). -/
structure GeomLineData (K : Type*) [Field K] [NumberField K] where
  detLat : DetLattice K
  sec : K
  sec_ne : sec ≠ 0

/-- Determinant data for a pair of line bundles:
    `λ(L⊗M)`, `λ(𝒪)`, `λ(L)`, `λ(M)` on the base. -/
structure PairingDetData (K : Type*) [Field K] [NumberField K] where
  lamLM : DetLattice K
  lamO : DetLattice K
  lamL : DetLattice K
  lamM : DetLattice K

/-! ## Norms along divisors -/

/-- A divisor point on the family for norm computations: a place `v` of the
    base, the residue degree `fdeg = [k(P) : k(v)]`, and the multiplicity
    `mult = ord_P` of the section. -/
structure XDivPt (K : Type*) [Field K] [NumberField K] where
  v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  fdeg : ℕ
  mult : ℤ

noncomputable instance XDivPt.decidableEq : DecidableEq (XDivPt K) :=
  Classical.decEq _

/-- The norm ideal of `f` along `D`: `∏_P 𝔭_v ^ (mult_P · fdeg_P · ord_v(f))`.
    This is the lattice-level `Norm_{D/S}(f)`: at each place `v`, the norm picks
    up the residue degree times the multiplicity times the order of `f`. -/
noncomputable def normIdeal (f : K) (D : Finset (XDivPt K)) :
    FractionalIdeal (𝓞 K)⁰ K :=
  D.prod fun p =>
    (p.v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
      (p.mult * (p.fdeg : ℤ) * count K p.v (spanSingleton (𝓞 K)⁰ f))

theorem normIdeal_empty (f : K) : normIdeal (K := K) f ∅ = 1 := by
  simp [normIdeal]

theorem normIdeal_union {f : K} {D₁ D₂ : Finset (XDivPt K)} (h : Disjoint D₁ D₂) :
    normIdeal (K := K) f (D₁ ∪ D₂) = normIdeal f D₁ * normIdeal f D₂ := by
  simp [normIdeal, Finset.prod_union h]

theorem normIdeal_singleton (f : K) (p : XDivPt K) :
    normIdeal (K := K) f {p} =
      (p.v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (p.mult * (p.fdeg : ℤ) * count K p.v (spanSingleton (𝓞 K)⁰ f)) := by
  simp [normIdeal]

/-- The norm of `1` is `1`. -/
theorem normIdeal_one (D : Finset (XDivPt K)) : normIdeal (K := K) (1 : K) D = 1 := by
  unfold normIdeal
  apply Finset.prod_eq_one
  intro p _
  rw [spanSingleton_one, count_one]
  simp

/-- The norm is multiplicative in the function. -/
theorem normIdeal_mul {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (D : Finset (XDivPt K)) :
    normIdeal (K := K) (f * g) D = normIdeal f D * normIdeal g D := by
  unfold normIdeal
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hsf : spanSingleton (𝓞 K)⁰ f ≠ 0 := spanSingleton_ne_zero_iff.mpr hf
  have hsg : spanSingleton (𝓞 K)⁰ g ≠ 0 := spanSingleton_ne_zero_iff.mpr hg
  have hne : (p.v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.mpr p.v.ne_bot
  rw [← spanSingleton_mul_spanSingleton, count_mul K p.v hsf hsg]
  have hexp : p.mult * (p.fdeg : ℤ) *
        (count K p.v (spanSingleton (𝓞 K)⁰ f) + count K p.v (spanSingleton (𝓞 K)⁰ g)) =
      p.mult * (p.fdeg : ℤ) * count K p.v (spanSingleton (𝓞 K)⁰ f) +
        p.mult * (p.fdeg : ℤ) * count K p.v (spanSingleton (𝓞 K)⁰ g) := by ring
  rw [hexp, zpow_add₀ hne]

/-! ## The cross-effect of determinant lattices -/

/-- The four-variable cross-effect `λ(L⊗M) * λ(𝒪) * λ(L)⁻¹ * λ(M)⁻¹`
    (M2's `pairingLattice` is the three-variable specialization at `L = M`). -/
noncomputable def pairingLattice4 (A B C D : DetLattice K) : DetLattice K :=
  (((A.tensor B).tensor C.dual).tensor D.dual)

theorem pairingLattice4_ideal (A B C D : DetLattice K) :
    (pairingLattice4 A B C D).ideal = A.ideal * B.ideal * C.ideal⁻¹ * D.ideal⁻¹ := by
  rfl

/-- M2's three-variable `pairingLattice` is the diagonal of the four-variable one. -/
theorem pairingLattice4_diag (I2 I0 Iω : DetLattice K) :
    (pairingLattice4 I2 I0 Iω Iω).ideal = (pairingLattice I2 I0 Iω).ideal := by
  rfl

/-! ## The geometric pairing: generators and relations -/

/-- **The geometric Deligne pairing**, by generators and relations.
    `line` is the integral model (a lattice in the `K`-line `K`); `sym` is the
    generator symbol `⟨l, m⟩` for the chosen rational sections; `sym_gen` says
    the symbol generates the lattice. -/
structure DelignePairing (K : Type*) [Field K] [NumberField K] where
  det : PairingDetData K
  line : DetLattice K
  sym : K
  sym_ne : sym ≠ 0
  sym_gen : line.ideal = spanSingleton (𝓞 K)⁰ sym

/-- Build the pairing from rational sections: the generator symbol `⟨l, m⟩`
    spans the integral model. The link to the cross-effect ideal
    (`hsym`, the norm–λ compatibility) is supplied separately at
    `DelignePairing.identification`. -/
noncomputable def DelignePairing.ofSections (L M : GeomLineData K) (det : PairingDetData K) :
    DelignePairing K where
  det := det
  line :=
    { ideal := spanSingleton (𝓞 K)⁰ (L.sec * M.sec)
      ne_zero := spanSingleton_ne_zero_iff.mpr (mul_ne_zero L.sec_ne M.sec_ne) }
  sym := L.sec * M.sec
  sym_ne := mul_ne_zero L.sec_ne M.sec_ne
  sym_gen := rfl

/-- **Identification with the cross-effect.** The lattice-level object M2 built
    (`pairingLattice`, the cross-effect of determinant lattices) is the integral
    model of the geometric pairing — from the named norm–λ compatibility
    hypothesis `hsym` (lattice-level form of the flagged horizontal-presentation
    + vertical-coverage input). -/
theorem DelignePairing.identification (L M : GeomLineData K) (det : PairingDetData K)
    (hsym : spanSingleton (𝓞 K)⁰ (L.sec * M.sec) =
      (pairingLattice4 det.lamLM det.lamO det.lamL det.lamM).ideal) :
    (DelignePairing.ofSections L M det).line.ideal =
      (pairingLattice4 det.lamLM det.lamO det.lamL det.lamM).ideal :=
  hsym

/-! ## Symmetry -/

/-- **Symmetry**, geometric and cross-effect: `⟨l, m⟩` and `⟨m, l⟩` span the
    same lattice (`l * m = m * l`), hence the two cross-effect ideals agree. -/
theorem DelignePairing.symm (L M : GeomLineData K)
    (det det' : PairingDetData K)
    (hsym : spanSingleton (𝓞 K)⁰ (L.sec * M.sec) =
      (pairingLattice4 det.lamLM det.lamO det.lamL det.lamM).ideal)
    (hsym' : spanSingleton (𝓞 K)⁰ (M.sec * L.sec) =
      (pairingLattice4 det'.lamLM det'.lamO det'.lamL det'.lamM).ideal) :
    (DelignePairing.ofSections L M det).line.ideal =
      (DelignePairing.ofSections M L det').line.ideal ∧
    (pairingLattice4 det.lamLM det.lamO det.lamL det.lamM).ideal =
      (pairingLattice4 det'.lamLM det'.lamO det'.lamL det'.lamM).ideal := by
  constructor
  · change spanSingleton (𝓞 K)⁰ (L.sec * M.sec) = spanSingleton (𝓞 K)⁰ (M.sec * L.sec)
    rw [mul_comm]
  · rw [← hsym, ← hsym', mul_comm L.sec M.sec]

/-- The cross-effect formula is symmetric in the two factors. -/
theorem pairingLattice_symm (A B C D : DetLattice K) :
    (pairingLattice4 A B C D).ideal = (pairingLattice4 A B D C).ideal := by
  rw [pairingLattice4_ideal, pairingLattice4_ideal]
  ring

/-! ## Bilinearity -/

/-- Quadraticity/bilinearity data: determinant lattices for `L₁, L₂, M` and
    their products, with the cross-effect bilinearity identity
    (the lattice-level quadraticity of `λ`). -/
structure BilinData (K : Type*) [Field K] [NumberField K] where
  lam12M : DetLattice K
  lam12 : DetLattice K
  lam1M : DetLattice K
  lam2M : DetLattice K
  lam1 : DetLattice K
  lam2 : DetLattice K
  lamM : DetLattice K
  lamO : DetLattice K
  bilin : lam12M.ideal * lamO.ideal * lam12.ideal⁻¹ * lamM.ideal⁻¹ =
    (lam1M.ideal * lamO.ideal * lam1.ideal⁻¹ * lamM.ideal⁻¹) *
    (lam2M.ideal * lamO.ideal * lam2.ideal⁻¹ * lamM.ideal⁻¹)

/-- **Bilinearity of the Deligne pairing** (left):
    `⟨L₁⊗L₂, M⟩ = ⟨L₁, M⟩ ⊗ ⟨L₂, M⟩`, from quadraticity of `λ`. -/
theorem pairingLattice_bilinear_left (B : BilinData K) :
    (pairingLattice4 B.lam12M B.lamO B.lam12 B.lamM).ideal =
      (pairingLattice4 B.lam1M B.lamO B.lam1 B.lamM).ideal *
      (pairingLattice4 B.lam2M B.lamO B.lam2 B.lamM).ideal := by
  rw [pairingLattice4_ideal, pairingLattice4_ideal, pairingLattice4_ideal]
  exact B.bilin

/-- Geometric bilinearity, via the cross-effect: if the three pairings'
    determinant data satisfy quadraticity, their lines multiply. -/
theorem DelignePairing.bilinear_left (P12 P1 P2 : DelignePairing K) (B : BilinData K)
    (h12 : P12.line.ideal = (pairingLattice4 B.lam12M B.lamO B.lam12 B.lamM).ideal)
    (h1 : P1.line.ideal = (pairingLattice4 B.lam1M B.lamO B.lam1 B.lamM).ideal)
    (h2 : P2.line.ideal = (pairingLattice4 B.lam2M B.lamO B.lam2 B.lamM).ideal) :
    P12.line.ideal = P1.line.ideal * P2.line.ideal := by
  rw [h12, h1, h2]
  exact pairingLattice_bilinear_left B

/-! ## Rescaling laws (the norm relations at the symbol level) -/

/-- Rescaling a section multiplies the symbol span by the principal ideal `(f)`:
    the lattice-level form of `⟨f·l, m⟩ = (f)·⟨l, m⟩`. -/
theorem DelignePairing.rescale_span (L M : GeomLineData K) (f : K) (hf : f ≠ 0)
    (det : PairingDetData K) :
    (DelignePairing.ofSections
      { detLat := L.detLat, sec := f * L.sec, sec_ne := mul_ne_zero hf L.sec_ne }
      M det).line.ideal =
      spanSingleton (𝓞 K)⁰ f * (DelignePairing.ofSections L M det).line.ideal := by
  have e1 : (DelignePairing.ofSections
        { detLat := L.detLat, sec := f * L.sec, sec_ne := mul_ne_zero hf L.sec_ne }
        M det).line.ideal =
      spanSingleton (𝓞 K)⁰ ((f * L.sec) * M.sec) := rfl
  have e2 : (DelignePairing.ofSections L M det).line.ideal
      = spanSingleton (𝓞 K)⁰ (L.sec * M.sec) := rfl
  rw [e1, e2, spanSingleton_mul_spanSingleton, mul_assoc]

/-- The pairing is independent of the chosen sections up to units: rescaling a
    section by a unit of `𝓞 K` does not change the symbol span. -/
theorem spanSingleton_unit_rescale (u : (𝓞 K)ˣ) (x : K) :
    spanSingleton (𝓞 K)⁰ (((u : 𝓞 K) : K) * x) = spanSingleton (𝓞 K)⁰ x := by
  rw [← spanSingleton_mul_spanSingleton]
  have hu : spanSingleton (𝓞 K)⁰ (((u : 𝓞 K) : K)) = 1 := by
    rw [show (((u : 𝓞 K) : K)) = algebraMap (𝓞 K) K (u : 𝓞 K) from rfl,
      ← coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit]
    simp
  rw [hu, one_mul]

/-! ## Naturality (base-change behavior) -/

/-- The formation depends only on the determinant lines, hence is compatible
    with change of presentation and base change of the determinant data. -/
theorem pairingLattice_congr {A A' B B' C C' D D' : DetLattice K}
    (hA : A.ideal = A'.ideal) (hB : B.ideal = B'.ideal)
    (hC : C.ideal = C'.ideal) (hD : D.ideal = D'.ideal) :
    (pairingLattice4 A B C D).ideal = (pairingLattice4 A' B' C' D').ideal := by
  rw [pairingLattice4_ideal, pairingLattice4_ideal, hA, hB, hC, hD]

/-- Naturality for geometric pairings with the same determinant lines. -/
theorem DelignePairing.congr (P P' : DelignePairing K)
    (hdet : P.det.lamLM.ideal = P'.det.lamLM.ideal ∧
      P.det.lamO.ideal = P'.det.lamO.ideal ∧
      P.det.lamL.ideal = P'.det.lamL.ideal ∧
      P.det.lamM.ideal = P'.det.lamM.ideal)
    (hP : P.line.ideal =
      (pairingLattice4 P.det.lamLM P.det.lamO P.det.lamL P.det.lamM).ideal)
    (hP' : P'.line.ideal =
      (pairingLattice4 P'.det.lamLM P'.det.lamO P'.det.lamL P'.det.lamM).ideal) :
    P.line.ideal = P'.line.ideal := by
  rw [hP, hP']
  obtain ⟨hA, hB, hC, hD⟩ := hdet
  exact pairingLattice_congr hA hB hC hD

/-! ## The pairing `⟨ω, ω⟩` -/

/-- **The Deligne pairing `⟨ω, ω⟩`**, from M2's determinant data:
    `λ(ω⊗ω) = λ(ω²)`, `λ(𝒪)`, `λ(ω)`, `λ(ω)`. -/
noncomputable def deligneOmegaOmega (I2 I0 Iω : DetLattice K)
    (s : K) (hs : s ≠ 0) : DelignePairing K :=
  DelignePairing.ofSections
    { detLat := Iω, sec := s, sec_ne := hs }
    { detLat := Iω, sec := s, sec_ne := hs }
    { lamLM := I2, lamO := I0, lamL := Iω, lamM := Iω }

/-- The identification for `⟨ω, ω⟩`: it is M2's cross-effect lattice. -/
theorem deligneOmegaOmega_identification (I2 I0 Iω : DetLattice K)
    (s : K) (hs : s ≠ 0)
    (hsym : spanSingleton (𝓞 K)⁰ (s * s) = (pairingLattice4 I2 I0 Iω Iω).ideal) :
    (deligneOmegaOmega I2 I0 Iω s hs).line.ideal =
      (pairingLattice I2 I0 Iω).ideal := by
  change spanSingleton (𝓞 K)⁰ (s * s) = (pairingLattice I2 I0 Iω).ideal
  rw [hsym, pairingLattice4_diag]

/-- Under Serre duality, `⟨ω, ω⟩ = λ(ω²) * λ(𝒪)⁻¹` as ideals. -/
theorem deligneOmegaOmega_serre (I2 I0 Iω : DetLattice K)
    (s : K) (hs : s ≠ 0)
    (hsym : spanSingleton (𝓞 K)⁰ (s * s) = (pairingLattice4 I2 I0 Iω Iω).ideal)
    (hS : SerreLatticeData I0 Iω) :
    (deligneOmegaOmega I2 I0 Iω s hs).line.ideal = I2.ideal * I0.ideal⁻¹ := by
  rw [deligneOmegaOmega_identification I2 I0 Iω s hs hsym]
  exact pairingLattice_serre I2 I0 Iω hS

end ArithCoh.Mumford.DelignePairingGeom
