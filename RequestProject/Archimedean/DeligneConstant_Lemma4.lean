module

public import RequestProject.Archimedean.DeligneConstant_Lemma1

/-!
# Deligne constant — Lemma 4: the Riemann–Roch metric (§9)

Definition 9.1, the exact-isometry Theorem 9.2, Theorem 9.3, and the
(9.6)–(9.8) delta relations. The sign analysis for §9 is documented in
`DeligneConstant.lean`.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstant

variable (ζd : ℝ)

/-- Definition 9.1 (log form): the Riemann–Roch log-metric with explicit
weight `w`: `h_RR = h_Q + w·a(g)/6`. The paper's Definition 9.1 is weight
`w = 1`; the IC2 line carries weight `r − 1` and Deligne pairings weight
`0`, as stated in the paper's (9.3)–(9.5). -/
@[expose] public def rrAdjust (hQ w a : ℝ) : ℝ := hQ + w * a / 6

/-- (9.2): weight 1 gives the `exp(2·a(g))` scaling of the 12th power. -/
public theorem rr_scale_twelve (hQ a : ℝ) :
    12 * rrAdjust hQ 1 a = 12 * hQ + 2 * a := by
  unfold rrAdjust; ring

/-- (9.3): weight `r−1` gives the `exp(2(1−r)·a(g))` scaling of the
inverse 12th power on the IC2 line (trivial for line sheaves, where
`IC2` is trivial). -/
public theorem rr_scale_inv_twelve (hQ r a : ℝ) :
    -(12 * rrAdjust hQ (r - 1) a) = -(12 * hQ) + 2 * (1 - r) * a := by
  unfold rrAdjust; ring

/-- Deligne's Quillen-metric computation ([D] p. 175), i.e. the paper's
(9.1): on `detH(E)^12` the Quillen log-norm exceeds the product of the
target log-norms by `2r·a(g)`. Named hypothesis (external theorem); the
sign is the reading under which the paper's proof of Theorem 9.2 closes. -/
public structure DeligneQuillenData where
  r : ℕ
  a : ℝ
  hQE12 : ℝ
  hQLr : ℝ
  hQMr : ℝ
  hQIC2 : ℝ
  /-- (9.1): `log H_{Q,E}^12 = −2r·a(g) + log H_{Q,L}^r + log H_{Q,M}^6
  + log H_{Q,IC2}^{−12}`. -/
  quillen_id : hQE12 = -2 * (r : ℝ) * a + hQLr + hQMr + hQIC2

/-- Theorem 9.2: with the Riemann–Roch metric the Deligne isomorphism is
an *exact* isometry. The proof is the paper's exponent arithmetic from
(9.1)–(9.5): `2 − 2r − 2(1−r) = 0`, verified by `ring`. -/
public theorem riemann_roch_exact_isometry (D : DeligneQuillenData) :
    (D.hQE12 + 2 * D.a)
      = D.hQLr + D.hQMr + (D.hQIC2 + 2 * (1 - (D.r : ℝ)) * D.a) := by
  rw [D.quillen_id]; ring

/-- Theorem 4.1 (named analytic input): on P¹,
`a(0) = −6·h_{Q,O,Ar}(1_O) + 4·log(2π)`. -/
public structure P1QuillenData where
  hQ_O : ℝ
  /-- Theorem 4.1. -/
  thm41 : wentworthJorgensonA0 ζd = -6 * hQ_O + 4 * Real.log (2 * Real.pi)

/-- Theorem 9.3: `6·h_{RR,O,Ar}(1_O) = 4·log(2π)`. The proof is pure
algebra from Definition 9.1 and Theorem 4.1 — exactly as the paper says
("follows directly"), which validates the `+` sign in Definition 9.1. -/
public theorem thm93_first (P : P1QuillenData ζd) :
    6 * rrAdjust P.hQ_O 1 (wentworthJorgensonA0 ζd)
      = 4 * Real.log (2 * Real.pi) := by
  have h := P.thm41
  unfold rrAdjust
  linarith [h]

/-- From (9.6) and Theorem 9.3: the paper's definition `δ(P¹) = −4·log(2π)`. -/
public theorem delta_P1 (P : P1QuillenData ζd) (deltaP1 : ℝ)
    (h96 : deltaP1 + 8 * Real.log (2 * Real.pi)
      = 6 * rrAdjust P.hQ_O 1 (wentworthJorgensonA0 ζd)) :
    deltaP1 = -4 * Real.log (2 * Real.pi) := by
  have h93 := thm93_first ζd P
  linarith [h96, h93]

/-- (9.8): `δ(X) + (4−2g)·log(2π) = 6·h_{RR,O,Ar,Δ^c}(1_O)`, from (9.6),
(9.7) and Corollary 9.4 (`h_{RR,Δ^c} = 0` on P¹, via Proposition 1.1). -/
public theorem rr_delta_relation (g : ℕ) (deltaX hRR_O hRRc_O : ℝ)
    (h96 : deltaX + 8 * Real.log (2 * Real.pi) = 6 * hRR_O)
    (h97 : 6 * hRR_O
      = (4 + 2 * (g : ℝ)) * Real.log (2 * Real.pi) + 6 * hRRc_O) :
    deltaX + (4 - 2 * (g : ℝ)) * Real.log (2 * Real.pi)
      = 6 * hRRc_O := by
  linarith [h96, h97]

end ArithCoh.Archimedean.DeligneConstant
