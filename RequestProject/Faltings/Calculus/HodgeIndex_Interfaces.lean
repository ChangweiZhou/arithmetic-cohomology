module

/-
  HodgeIndex_Interfaces.lean — named interfaces for Theorem 4.

  FibreFamily: finitely many places with fibre intersection data
  (Thm 4b: V = ⊕_v V_v, block-diagonal pairing).
  NeronTateInput: the named analytic inputs for 4c (RR growth = Thm 3,
  hermitian bundle identification, Néron–Tate height growth).
  OrthoDecomp: the named decomposition for 4e.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Defs
public import RequestProject.Faltings.Calculus.HodgeIndex_Pairing

namespace FaltingsCalculus

/-- A family of fibres over finitely many places (finite + infinite;
for v ∈ S_∞, r_v = 1 and V_v = ℝ·F_v). -/
public structure FibreFamily where
  Place : Type
  [fintypePlace : Fintype Place]
  rank : Place → ℕ
  fibre : ∀ v, FibrePairing (rank v)
  conn : ∀ v, FibreConnected (fibre v).M
  rankPos : ∀ v, 0 < rank v

attribute [instance] FibreFamily.fintypePlace

/-- The total fibre-component space V = ⊕_v V_v (Thm 4b). -/
@[expose]
public def TotalFibre (F : FibreFamily) : Type :=
  ∀ v : F.Place, Fin (F.rank v) → ℝ

/-- Block-diagonal intersection pairing on V (the V_v's are perpendicular). -/
@[expose]
public def totalPair (F : FibreFamily) (b c : TotalFibre F) : ℝ :=
  ∑ v, fibPair (F.fibre v).M (b v) (c v)

/-- Named inputs for Theorem 4c (p.408–409): the derivation of
`(D,D) = −2[K:ℚ]·ĥ(Θ(D))` from Riemann–Roch (Theorem 3).
`rrGrowth` is Theorem 3's output (sibling stream's territory);
`bundleId` is the hermitian identification χ(R¹π_*(𝔛⊗𝒴)) ≅ 𝒪(−Θ);
`heightGrowth` is Néron–Tate theory. The factor 4 is the paper's
Néron–Tate normalization (ĥ = lim 4^{−n} h∘[2^n]). -/
public structure NeronTateInput (V : Type*) [AddCommGroup V] [Module ℝ V]
    (P : ArakelovPairing V) where
  x : V
  Kdeg : ℝ
  nt : ℝ
  nt_nonneg : 0 ≤ nt
  c₁ : ℝ
  c₀ : ℝ
  d₁ : ℝ
  d₀ : ℝ
  degLHS : ℤ → ℝ
  heightAt : ℤ → ℝ
  rrGrowth : ∀ n : ℤ, degLHS n = 2 * P.pair x x * (n : ℝ) ^ 2 + c₁ * n + c₀
  bundleId : ∀ n : ℤ, degLHS n = -Kdeg * heightAt n
  heightGrowth : ∀ n : ℤ, heightAt n = 4 * nt * (n : ℝ) ^ 2 + d₁ * n + d₀

/-- Named interface for Theorem 4e (p.409–410): orthogonal decomposition of
a divisor perpendicular to a fibre into its V-part (NSD by 4b) and its
Mordell–Weil part (NSD by 4c, since the Néron–Tate height is ≥ 0). -/
public structure OrthoDecomp (V : Type*) [AddCommGroup V] [Module ℝ V]
    (P : ArakelovPairing V) where
  vPart : V → V
  wPart : V → V
  decomp : ∀ x, vPart x + wPart x = x
  orth : ∀ x, P.pair (vPart x) (wPart x) = 0
  vNSD : ∀ x, P.pair (vPart x) (vPart x) ≤ 0
  wNSD : ∀ x, P.pair (wPart x) (wPart x) ≤ 0

end FaltingsCalculus
