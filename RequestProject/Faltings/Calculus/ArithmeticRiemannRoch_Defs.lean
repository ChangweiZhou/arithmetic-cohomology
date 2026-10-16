module

public import Mathlib.Data.Real.Basic

/-!
# Arithmetic Riemann–Roch, definitions (Faltings, *Calculus on Arithmetic Surfaces*, §4)

Second-worker slice: Theorem 3 (arithmetic Riemann–Roch). Shared interfaces:
`ArakelovData` (divisor group + symmetric bilinear `(·,·)` + `ω`), `RRData`
(adds `χ`), the three named move-data structures (the paper's deep inputs:
Theorem 1 iii) + residue + §2; Riemann–Roch for curves; adjunction), and
`defect` (the quantity Theorem 3 kills).

Design note: `Div` is an explicit parameter with the `AddCommGroup` as an
instance-implicit parameter, so there is a single instance term everywhere
(this keeps `rw`/`simp` pattern matching sound).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

/-- Arakelov divisor group with Faltings' symmetric bilinear intersection
    product `(·,·)` and the relative dualizing class `ω`. -/
public structure ArakelovData (Div : Type u) [AddCommGroup Div] where
  ipair : Div → Div → ℝ
  ipair_symm : ∀ d e, ipair d e = ipair e d
  ipair_add_left : ∀ d e f, ipair (d + e) f = ipair d f + ipair e f
  ipair_add_right : ∀ d e f, ipair d (e + f) = ipair d e + ipair d f
  omega : Div

/-- Adds the Euler characteristic `χ(D) = χ(𝒪(D))` and `χ(𝒪_X)`. -/
public structure RRData (Div : Type u) [AddCommGroup Div]
    extends ArakelovData Div where
  chi : Div → ℝ
  chiO : ℝ
  chiO_eq : chi 0 = chiO

/-- The defect of Theorem 3: `χ(D) − (½(D, D−ω) + χ(𝒪))`. -/
@[expose] public def defect {D : Type u} [AddCommGroup D] (R : RRData D) (d : D) : ℝ :=
  R.chi d - (1 / 2 * R.ipair d (d - R.omega) + R.chiO)

/-- Section move (paper §4, via Theorem 1 iii) + residue map + §2):
    adding `s(B)` changes `χ` by `(D + s(B), s(B))`; `adjunction` is
    `(s(B), s(B)) = −(ω, s(B))`. -/
public structure SectionMoveData {D : Type u} [AddCommGroup D] (R : RRData D) where
  sect : D
  adjunction : R.ipair sect sect = -R.ipair R.omega sect
  chi_pullback : ∀ d : D,
    R.chi (d + sect) - R.chi d = R.ipair (d + sect) sect

/-- Fibre-component move (Riemann–Roch for curves + adjunction on `C`):
    with the **Arakelov** pairing (which for vertical components already
    contains the `log(q_v)` factor), `chi_change` is
    `((D+C), C) + log(q_v) * (1 − g(C))` — the curve-RR increment, where
    `((D+C), C)` is the Arakelov degree of `(D+C)|_C`;
    `bridge` equates it with `½(C, 2D + C − ω)`. -/
public structure FibreComponentData {D : Type u} [AddCommGroup D] (R : RRData D) where
  comp : D
  genus : ℝ
  logqv : ℝ
  chi_change : ∀ d : D,
    R.chi (d + comp) - R.chi d
      = R.ipair (d + comp) comp + logqv * (1 - genus)
  bridge : ∀ d : D,
    R.ipair (d + comp) comp + logqv * (1 - genus)
      = 1 / 2 * R.ipair comp (d + d + comp - R.omega)

/-- Fibre-multiple move ("easy to check (Riemann-Roch for curves)"). -/
public structure FibreMoveData {D : Type u} [AddCommGroup D] (R : RRData D) where
  fibre : D
  match_fibre : ∀ (d : D) (n : ℤ),
    R.chi (d + n • fibre) - R.chi d
      = 1 / 2 * (R.ipair (d + n • fibre) (d + n • fibre - R.omega)
          - R.ipair d (d - R.omega))

/-- Infinite-fibre move (Faltings §2 + Theorem 1(ii)): adding the archimedean
    fibre with a REAL coefficient `r` changes `χ` and `½(D, D−ω)` by the same
    amount. Arakelov divisors carry real coefficients at infinity (§2,
    pp. 389–390), so the `Reachable` inductive needs this constructor with
    real (not just integer) coefficients. The `match_inf` law is the
    archimedean analogue of `FibreMoveData.match_fibre`; its geometric
    content is Theorem 1(ii) (metric scaling), see
    `InfiniteMoveArchimedean.lean`. -/
public structure InfFibreMoveData {D : Type u} [AddCommGroup D] (R : RRData D) where
  infFibre : ℝ → D
  match_inf : ∀ (d : D) (r : ℝ),
    R.chi (d + infFibre r) - R.chi d
      = 1 / 2 * (R.ipair (d + infFibre r) (d + infFibre r - R.omega)
          - R.ipair d (d - R.omega))

end ArithCoh.Faltings.Calculus
