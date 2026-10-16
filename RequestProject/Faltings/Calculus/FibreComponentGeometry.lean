module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma1
public import Mathlib.Tactic.LinearCombination

/-!
# Fibre component geometry (Faltings 1984, §4, Theorem 3 proof)

For an irreducible component `C` of a fibre `F_v` (v finite), the paper's
proof of Theorem 3 uses:
- **Riemann-Roch on curves**: changing `D` to `D + C` augments `χ` by
  `((D+C), C) + log(q_v) * (1 - g(C))` (Arakelov pairing: `((D+C), C)`
  is the Arakelov degree of `(D+C)|_C`, already containing `log(q_v)`)
- **Adjunction**: `(C, C + ω) = 2 * log(q_v) * (g(C) - 1)`

## Normalization

`R.ipair` is the **Arakelov** pairing: for a vertical component `C` it
already contains the `log(q_v)` factor. Hence the curve-RR increment is
`((D+C), C) + log(q_v) * (1 - g(C))` — the `logqv *` multiplies only the
`1 - genus` term, NOT the pairing term. (The earlier version of this
file multiplied the whole `(ipair + 1 - genus)` by `logqv`, double-counting
the log factor and making the `bridge` inconsistent unless `logqv = 1`.)

With this normalization the `bridge`
`((D+C), C) + logqv * (1-g) = ½(C, 2D + C − ω)`
is a **theorem**, proved below (`fibre_bridge`) from adjunction
`(C,C) + (C,ω) = 2 * logqv * (g-1)` plus the bilinearity of `ipair` —
not an extra hypothesis.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- Geometric input for a fibre component.

    - `comp`: the irreducible fibre component `C`
    - `genus`: the arithmetic genus `g(C)`
    - `logqv`: `log(q_v)` for the finite place `v`
    - `adjunction`: the Arakelov adjunction formula
      `(C, C + ω) = 2 * log(q_v) * (g(C) - 1)`
    - `curve_rr`: the arithmetic `χ` changes by the curve RR formula.
      This is the geometric content of Riemann-Roch on the curve `C`:
      the increment is the Arakelov degree `((D+C), C)` of `(D+C)|_C`
      plus `log(q_v) * (1 - genus)`. Note the `logqv` multiplies only
      the `1 - genus` term: `R.ipair` is the Arakelov pairing and
      already contains `log(q_v)` for the vertical component `C`.
-/
public structure FibreComponentGeometry (R : RRData D) where
  comp : D
  genus : ℝ
  logqv : ℝ
  adjunction : R.ipair comp comp + R.ipair comp R.omega
    = 2 * logqv * (genus - 1)
  curve_rr : ∀ d : D,
    R.chi (d + comp) - R.chi d
      = R.ipair (d + comp) comp + logqv * (1 - genus)

/-- The geometric input packages directly as `FibreComponentData`:
    no extra fields are needed, because the `bridge` is a theorem
    (`fibre_bridge` below), not a hypothesis. -/
public structure FibreComponentDataInput (R : RRData D) extends
    FibreComponentGeometry R where

/-- **The bridge is provable, not assumed.**

    `((D+C), C) + logqv * (1-g) = ½(C, 2D + C − ω)`.

    Proof: expand the LHS by `ipair_add_left` to
    `(D,C) + (C,C) + logqv*(1-g)`; adjunction gives
    `logqv*(1-g) = -((C,C) + (C,ω))/2`, so the LHS is
    `(D,C) + (C,C)/2 - (C,ω)/2`. The RHS expands by
    `ipair_add_right`/`ipair_sub_right` to
    `½(2(C,D) + (C,C) - (C,ω))`, and `ipair_symm` identifies
    `(D,C) = (C,D)`. -/
public theorem fibre_bridge (R : RRData D) (G : FibreComponentGeometry R)
    (d : D) :
    R.ipair (d + G.comp) G.comp + G.logqv * (1 - G.genus)
      = 1 / 2 * R.ipair G.comp (d + d + G.comp - R.omega) := by
  have hL : R.ipair (d + G.comp) G.comp
      = R.ipair d G.comp + R.ipair G.comp G.comp :=
    R.toArakelovData.ipair_add_left d G.comp G.comp
  have hadj : G.logqv * (1 - G.genus)
      = -(R.ipair G.comp G.comp + R.ipair G.comp R.omega) / 2 := by
    have h := G.adjunction
    linear_combination h / 2
  have hR : R.ipair G.comp (d + d + G.comp - R.omega)
      = 2 * R.ipair G.comp d + R.ipair G.comp G.comp
        - R.ipair G.comp R.omega := by
    rw [ipair_sub_right R.toArakelovData G.comp (d + d + G.comp) R.omega,
      R.toArakelovData.ipair_add_right G.comp (d + d) G.comp,
      R.toArakelovData.ipair_add_right G.comp d d]
    ring
  rw [hL, hadj, hR, R.toArakelovData.ipair_symm d G.comp]
  ring

/-- Package the geometric input as `FibreComponentData`. -/
public def FibreComponentData.ofInput (R : RRData D)
    (G : FibreComponentDataInput R) : FibreComponentData R where
  comp := G.comp
  genus := G.genus
  logqv := G.logqv
  chi_change := G.curve_rr
  bridge := fun d => fibre_bridge R G.toFibreComponentGeometry d

end ArithCoh.Faltings.Calculus
