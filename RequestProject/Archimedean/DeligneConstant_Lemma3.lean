module

public import RequestProject.Archimedean.DeligneConstant_Lemma1
public import Mathlib.Tactic.Linarith

/-!
# Deligne constant — Lemma 3: `a(0)` evaluation and Quillen–Faltings

Theorem 6.3's `a(0)` via P¹ structure constants, and Theorem 7.3
(`δ + 8log2π = −6c + a(g)`) from the three metric relations.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstant

variable (ζd : ℝ)

/-- Theorem 6.3's analytic input: the P¹ structure constants. The spectral
computation (Lemma 6.2, Kronecker's limit formula) identifying them with
the zeta-value expression is analytic content; `wentworthJorgensonA0` is
defined as that expression, so `spectral_a0` is the theorem's content. -/
public structure A0SpectralData where
  /-- `c_{Δ,Ar}(P¹)`: structure constant for the Arakelov metric. -/
  cAr : ℝ
  /-- `c^c_{Δ,Ar}(P¹)`: structure constant for the `Δ^c = Δ/2π` operator. -/
  cCAr : ℝ
  /-- Additional Remark (end of §6):
  `6·c_{Δ,Ar}(P¹) + 4·log(2π) = 6·c^c_{Δ,Ar}(P¹)`. -/
  remark6 : 6 * cAr + 4 * Real.log (2 * Real.pi) = 6 * cCAr
  /-- Theorem 6.3, spectral form: `a(0) = 6·c^c_{Δ,Ar}(P¹)`. -/
  spectral_a0 : wentworthJorgensonA0 ζd = 6 * cCAr

/-- Theorem 6.3, second form: `a(0) = 6·c_{Δ,Ar}(P¹) + 4·log(2π)`. -/
public theorem a0_via_cAr (S : A0SpectralData ζd) :
    wentworthJorgensonA0 ζd = 6 * S.cAr + 4 * Real.log (2 * Real.pi) := by
  have h1 := S.spectral_a0
  have h2 := S.remark6
  linarith [h1, h2]

/-- The three metric relations of §7. (R1) comes from Theorem 1.2 + Theorem
7.2 (spin-1/2 bosonization); (R2) is the definition of Faltings' `δ`;
(R3) is Theorem 7.4, whose proof (Chern-form equality plus the `2π`
normalizations from residue maps and Serre duality) is analytic geometry. -/
public structure MetricRelations where
  a : ℝ
  c : ℝ
  delta : ℝ
  hQ : ℝ
  hF : ℝ
  hTheta : ℝ
  /-- (R1): `h_Q = (a(g) − 2·c_{Δ,Ar})/4 + h_Θ`. -/
  rel_Q : hQ = (a - 2 * c) / 4 + hTheta
  /-- (R2): `h_F = δ/4 + h_Θ` (definition of Faltings' delta). -/
  rel_F : hF = delta / 4 + hTheta
  /-- (R3) = Theorem 7.4: `h_F = −c_{Δ,Ar} − 2·log(2π) + h_Q`. -/
  rel_FQ : hF = -c - 2 * Real.log (2 * Real.pi) + hQ

/-- Theorem 7.3: `δ(X) + 8·log(2π) = −6·c_{Δ,Ar}(X) + a(g)` — the paper's
internal-consistency check, proved from the three relations. -/
public theorem faltings_delta_identity (M : MetricRelations) :
    M.delta + 8 * Real.log (2 * Real.pi) = -6 * M.c + M.a := by
  have h := M.rel_F
  rw [M.rel_FQ, M.rel_Q] at h
  linarith [h]

end ArithCoh.Archimedean.DeligneConstant
