module

public import RequestProject.Faltings.Calculus.HodgeIndexFormal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — Hodge index consequences

Theorem 4b) for fibre families, 4c) Néron–Tate (named), 4d) signature (named),
4e) NSD ⊥ fibre (named). **Proved:** the torsion corollary.
All parameters explicit (no `variable` shadowing).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

/-- A finite family of fibre spaces, pairwise orthogonal. -/
public structure HodgeFamily (Div : Type) [AddCommGroup Div] [Module ℝ Div]
    (ip : CalcPairing Div) (ι : Type) [Fintype ι] [DecidableEq ι] where
  fib : ι → FibreData Div
  zar : ∀ i, ZariskiInput ip (fib i)
  orth : ∀ i j : ι, i ≠ j → ∀ (c₁ : Fin (fib i).n → ℝ) (c₂ : Fin (fib j).n → ℝ),
    ip.pair (∑ k, c₁ k • (fib i).comp k) (∑ l, c₂ l • (fib j).comp l) = 0

/-- Theorem 4b): NSD on `V = ⊕_v V_v`, from 4a) + orthogonality. -/
public theorem hodge_b {Div : Type} [AddCommGroup Div] [Module ℝ Div]
    {ip : CalcPairing Div} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : HodgeFamily Div ip ι) (c : ∀ i, Fin (F.fib i).n → ℝ) :
    ip.pair (∑ i, ∑ k, c i k • (F.fib i).comp k)
      (∑ i, ∑ k, c i k • (F.fib i).comp k) ≤ 0 := by
  apply nsd_sum_of_orthogonal ip Finset.univ _
  · intro i _
    exact (F.zar i).nsd (c i)
  · intro i _ j _ hij
    exact F.orth i j hij (c i) (c j)

/-- Néron–Tate height data (nonnegativity is formal for heights). -/
public structure NeronTateData (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  height : MetrizedBundle Div → ℝ
  height_nonneg : ∀ B, 0 ≤ height B

/-- Theorem 4c) (named): `(D,D) = 2[K:ℚ]·ĥ(𝒪(D))` for `D ⊥ V_v`, `deg D = 0`. -/
public structure HodgeCNamed {X : ArithmeticSurface} {Div : Type}
    [AddCommGroup Div] [Module ℝ Div]
    (S : ArakelovSetup X Div) (ip : CalcPairing Div)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : HodgeFamily Div ip ι) (nt : NeronTateData Div) : Prop where
  hodge_c : ∀ D : Div,
    (∀ i (c : Fin (F.fib i).n → ℝ),
      ip.pair D (∑ k, c k • (F.fib i).comp k) = 0) →
    S.deg D = 0 →
    ip.pair D D = 2 * X.fieldDegreeR * nt.height ⟨D, 0⟩

/-- Theorem 4e) (named): NSD on divisors perpendicular to a fibre. -/
public structure HodgeEData {Div : Type} [AddCommGroup Div] [Module ℝ Div]
    (ip : CalcPairing Div) where
  fibreClass : Div
  nsd_perp : ∀ D, ip.pair D fibreClass = 0 → ip.pair D D ≤ 0

/-- Theorem 4d) (named): Lorentzian signature — one positive direction. -/
public structure HodgeSignatureData {Div : Type} [AddCommGroup Div] [Module ℝ Div]
    (ip : CalcPairing Div) where
  posDir : Div
  posDir_sq : 0 < ip.pair posDir posDir
  neg_on_perp : ∀ D, ip.pair D posDir = 0 → ip.pair D D ≤ 0

/-- Proved: `D ⊥ V_v`, `deg D = 0`, `D ⊥ F_v` ⟹ `ĥ(𝒪(D)) = 0`
    (so `𝒪(D)` is torsion in the Jacobian). -/
public theorem hodge_torsion {X : ArithmeticSurface} {Div : Type}
    [AddCommGroup Div] [Module ℝ Div]
    (S : ArakelovSetup X Div) (ip : CalcPairing Div)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : HodgeFamily Div ip ι) (nt : NeronTateData Div)
    (hc : HodgeCNamed S ip F nt) (he : HodgeEData ip) (D : Div)
    (hperp : ∀ i (c : Fin (F.fib i).n → ℝ),
      ip.pair D (∑ k, c k • (F.fib i).comp k) = 0)
    (hdeg : S.deg D = 0) (hf : ip.pair D he.fibreClass = 0) :
    nt.height ⟨D, 0⟩ = 0 := by
  have hcc := hc.hodge_c D hperp hdeg
  have hle := he.nsd_perp D hf
  have hnn := nt.height_nonneg ⟨D, 0⟩
  have hpos : (0:ℝ) < 2 * X.fieldDegreeR := by
    have h := X.fieldDegreeR_pos
    linarith
  nlinarith [hcc, hle, hnn, hpos]

end ArithCoh.Faltings.Calculus.Formal
