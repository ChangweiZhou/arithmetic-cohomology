module

public import RequestProject.Mumford.MumZero

/-!
# Finite-cover transport of the Mumford defect: formal bookkeeping

Formal companion to `docs/MUM_FINITE_COVER_TRANSPORT_2026-10-04.md`. As in `MumZero`, lines on
`S = Spec 𝓞_K` are written additively in an abelian group `G`, and the geometric identities enter as
explicit hypotheses. Nothing geometric is proved here. The file checks the exponent bookkeeping of
the transport calculation and isolates the one identity that the listed tools do not supply.

For a finite flat, generically étale cover `f : X ⟶ Y` of degree `d` between regular arithmetic
surfaces, with `A = f_* 𝒪_X`, different divisor `R` and discriminant divisor `B = f_* R`:

* `mumDef λ ωω Δ = 12 λ - ωω - Δ` is the Mumford defect `λ(𝒪)^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ 𝒪(-Δ)`.
* `grrTwo ic₂ dd rr δ = 12 IC₂(A) - 6 ⟨det A, det A⟩ + ⟨R, R⟩ + Δ_{X/Y}` is the degree-two
  Grothendieck–Riemann–Roch defect of `f`, i.e. `12 ch₂(f_* 𝒪_X) - f_*(R² + c₂(Ω_{X/Y}))`.
* **`mumDef_transport`.** From the transitivity of `λ` along `f`, Riemann–Hurwitz for `ω`, the
  projection formula, transitivity of the cotangent complex, `(det A)^{⊗2} ≅ 𝒪(-B)` and the
  rank-`d` Riemann–Roch on `Y`,
  `MumDef(X) = d · MumDef(Y) - GRR₂(f)`.
  All terms in `⟨ω_Y, 𝒪(B)⟩` cancel (coefficients `3 - 2 - 1 = 0`).
* **`grrTwo_benchmark`.** On the benchmark `Y = ℙ¹_S` with `D = f⁻¹(∞)`:
  - Beilinson's resolution gives `IC₂(A) = r' λ(A) - (r' + 1) λ(A(-1))`.
  - The insertion sequence gives `λ_X(𝒪(-D)) = λ_X(𝒪) - λ(𝒪_D)`.
  - Together, `GRR₂(f) = -12 λ_X(𝒪) + T` with `T` free of `λ_X(𝒪)`.
* **`mumDef_benchmark_iff`.** Hence, given `MumDef(ℙ¹) = 0`, the transport identity `GRR₂(f) = 0`
  is equivalent to the explicit formula `12 λ_X(𝒪) = T`, which is the Mumford relation for `X`
  itself. The finite-cover transport does not reduce `MUM(X)` to dimension-zero data.
-/

@[expose] public section

namespace ArithCoh.Mumford.FiniteCover

variable {G : Type*} [AddCommGroup G]

/-- The Mumford defect `12 λ(𝒪) - ⟨ω, ω⟩ - Δ`, written additively. -/
def mumDef (lam ωω Δ : G) : G := (12 : ℤ) • lam - ωω - Δ

/-- The degree-two Grothendieck–Riemann–Roch defect of a finite cover:
`12 IC₂(A) - 6 ⟨det A, det A⟩ + ⟨R, R⟩ + Δ_{X/Y}`. -/
def grrTwo (ic₂ detAdetA rr Δrel : G) : G :=
  (12 : ℤ) • ic₂ - (6 : ℤ) • detAdetA + rr + Δrel

/-- **Transport of the Mumford defect along a finite cover.**

Hypotheses, written additively:
* `hA`: `λ_X(𝒪_X) = λ_Y(A)` (transitivity of `λ`, `f` finite);
* `hω`: `⟨ω_X, ω_X⟩ = d ⟨ω_Y, ω_Y⟩ + 2 ⟨ω_Y, 𝒪(B)⟩ + ⟨R, R⟩` (Riemann–Hurwitz `ω_X = f^*ω_Y(R)`,
  the projection formula, `N_f 𝒪(R) = 𝒪(B)`);
* `hΔ`: `Δ_X = d Δ_Y + ⟨ω_Y, 𝒪(B)⟩ + Δ_{X/Y}` (transitivity of the cotangent complex and the
  Whitney formula for `c₂`);
* `hdisc`: `2 ⟨det A, ω_Y⟩ = -⟨ω_Y, 𝒪(B)⟩` (trace form, `(det A)^{⊗2} ≅ 𝒪(-B)`);
* `hRR`: `12 λ_Y(A) = 12 d λ_Y(𝒪) + 6 ⟨det A, det A ⊗ ω_Y^{-1}⟩ - 12 IC₂(A)` (rank-`d` RR on `Y`).

Conclusion: `MumDef(X) = d · MumDef(Y) - GRR₂(f)`. -/
theorem mumDef_transport (d : ℤ)
    (lamX lamY lamA ωωX ωωY ΔX ΔY ωB rr Δrel ic₂ detAdetA detAω : G)
    (hA : lamX = lamA)
    (hω : ωωX = d • ωωY + (2 : ℤ) • ωB + rr)
    (hΔ : ΔX = d • ΔY + ωB + Δrel)
    (hdisc : (2 : ℤ) • detAω = -ωB)
    (hRR : (12 : ℤ) • lamA =
      (12 * d) • lamY + (6 : ℤ) • (detAdetA - detAω) - (12 : ℤ) • ic₂) :
    mumDef lamX ωωX ΔX = d • mumDef lamY ωωY ΔY - grrTwo ic₂ detAdetA rr Δrel := by
  have h6 : (6 : ℤ) • detAω = -((3 : ℤ) • ωB) := by
    rw [show (6 : ℤ) = 3 * 2 by norm_num, mul_smul, hdisc, smul_neg]
  unfold mumDef grrTwo
  rw [hA, hω, hΔ, hRR, smul_sub (6 : ℤ) detAdetA detAω, h6]
  module

/-- **The transport identity on the benchmark contains `-12 λ_X(𝒪)`.**

On `Y = ℙ¹_S`, with `A = f_* 𝒪_X`, `D = f⁻¹(∞)` and `r' = χ(f^* 𝒪(-1))`:
* `hA`: `λ_X(𝒪) = λ_Y(A)`;
* `hBei`: `IC₂(A) = r' λ(A) - (r' + 1) λ(A(-1))` (Beilinson's resolution of the diagonal);
* `hIns`: `λ(A(-1)) = λ_X(𝒪(-D)) = λ_X(𝒪) - λ(𝒪_D)` (insertion sequence, `lambdaClass_insertion`).

Then `GRR₂(f) = -12 λ_X(𝒪) + (12 (r' + 1) λ(𝒪_D) - 6 ⟨det A, det A⟩ + ⟨R, R⟩ + Δ_{X/Y})`. -/
theorem grrTwo_benchmark (r' : ℤ) (lamX lamA lamAm1 detOD ic₂ detAdetA rr Δrel : G)
    (hA : lamX = lamA)
    (hBei : ic₂ = r' • lamA - (r' + 1) • lamAm1)
    (hIns : lamAm1 = lamX - detOD) :
    grrTwo ic₂ detAdetA rr Δrel =
      -((12 : ℤ) • lamX) +
        ((12 * (r' + 1)) • detOD - (6 : ℤ) • detAdetA + rr + Δrel) := by
  unfold grrTwo
  rw [hBei, hIns, ← hA]
  module

/-- **On the benchmark, the transport identity is the Mumford relation for `X`.** If
`MumDef(ℙ¹_S) = 0`, then `MumDef(X) = 0` iff
`12 λ_X(𝒪) = 12 (r' + 1) λ(𝒪_D) - 6 ⟨det A, det A⟩ + ⟨R, R⟩ + Δ_{X/Y}`. This is an explicit
formula for `λ_X(𝒪)^{12}`, i.e. `MUM(X)` itself. The cover rewrites `MUM(X)`; it does not prove it. -/
theorem mumDef_benchmark_iff (d r' : ℤ)
    (lamX lamY lamA lamAm1 detOD ωωX ωωY ΔX ΔY ωB rr Δrel ic₂ detAdetA detAω : G)
    (hA : lamX = lamA)
    (hω : ωωX = d • ωωY + (2 : ℤ) • ωB + rr)
    (hΔ : ΔX = d • ΔY + ωB + Δrel)
    (hdisc : (2 : ℤ) • detAω = -ωB)
    (hRR : (12 : ℤ) • lamA =
      (12 * d) • lamY + (6 : ℤ) • (detAdetA - detAω) - (12 : ℤ) • ic₂)
    (hBei : ic₂ = r' • lamA - (r' + 1) • lamAm1)
    (hIns : lamAm1 = lamX - detOD)
    (hY : mumDef lamY ωωY ΔY = 0) :
    mumDef lamX ωωX ΔX = 0 ↔
      (12 : ℤ) • lamX = (12 * (r' + 1)) • detOD - (6 : ℤ) • detAdetA + rr + Δrel := by
  rw [mumDef_transport d lamX lamY lamA ωωX ωωY ΔX ΔY ωB rr Δrel ic₂ detAdetA detAω hA hω hΔ
      hdisc hRR, hY, smul_zero, zero_sub,
    grrTwo_benchmark r' lamX lamA lamAm1 detOD ic₂ detAdetA rr Δrel hA hBei hIns, neg_eq_zero]
  constructor
  · intro h
    rw [neg_add_eq_zero] at h
    exact h
  · intro h
    rw [neg_add_eq_zero]
    exact h

/-- **Benchmark normalisation of `⟨ω, ω⟩` on `ℙ(E)`.** With `⟨𝒪(1), 𝒪(1)⟩ = det E`,
`⟨𝒪(1), π^*N⟩ = N` and `ω = 𝒪(-2) ⊗ π^* det E`, the exponent of `det E` in `⟨ω, ω⟩` is
`4 - 2·2 + 0 = 0`. -/
theorem benchmark_omega_omega_exponent : (4 : ℤ) - 2 * 2 + 0 = 0 := by norm_num

/-- **Benchmark consistency with DRR.** For `L = 𝒪(n)` on `ℙ(E)`, `λ(𝒪(n)) = (det E)^{n(n+1)/2}`
and `⟨𝒪(n), 𝒪(n) ⊗ ω^{-1}⟩^6 = (det E)^{6 n (n + 1)}`. -/
theorem benchmark_drr_exponent (n : ℤ) : 6 * (n * (n + 2) - n) = 12 * (n * (n + 1)) / 2 := by
  have h : 12 * (n * (n + 1)) = 2 * (6 * (n * (n + 1))) := by ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- **Regression: double covers of `ℙ¹_S`** (exponents of the line `N` with
`det A = π^*N ⊗ 𝒪(-g-1)`):
- `λ_X(𝒪) = -g`, `λ(𝒪_D) = 1` and `r' + 1 = -g`;
- `⟨det A, det A⟩ = -2(g+1)`, `⟨R,R⟩ = -4(g+1)` and `Δ_{X/Y} = ⟨B, B⟩ = -8(g+1)`.

The explicit formula `12 λ_X(𝒪) = T` holds. -/
theorem doubleCover_benchmark_regression (g : ℤ) :
    (12 : ℤ) * (-g) = (12 * (-g)) * 1 - 6 * (-2 * (g + 1)) + (-4 * (g + 1)) + (-8 * (g + 1)) := by
  ring

end ArithCoh.Mumford.FiniteCover
