import RequestProject.Deligne.OmegaPrincipalInst
import RequestProject.Deligne.VecBundleRR

/-!
# Deligne–Riemann–Roch for curves: Theorem 9.9 of "Le déterminant de la cohomologie" (worker I)

The recommended single entry point is **`drr_curve`**. Scope: curves only, in the class the
branch formalizes (`P1Cover`: a curve `X` finite and locally free over `ℙ¹_R`, given in two
charts). It is **not** Theorem 9.9 for arbitrary proper smooth curves over arbitrary bases.

## The hypotheses of `drr_curve`, all explicit

1. `R`: a commutative ring, `Nontrivial`, with `Spec R` connected (`PreconnectedSpace`). Needed
   for the ranks of the perfect models (degree bookkeeping), not a geometric input.
2. `C : P1Cover R`: the curve. `A₀ ⊇ R[x]`, `A₁ ⊇ R[y]`, overlap `A₀₁`, with `R[x]`-, `R[y]`-,
   `R[x^±]`-linear coordinates `A₀ ≅ R[x]^d`, `A₁ ≅ R[y]^d`, `A₀₁ ≅ R[x^±]^d` (i.e. `π_*𝒪_X` is
   free of rank `d` on both charts of `ℙ¹_R`, with transition matrix `g`). Data, not an
   assumption about `X` beyond being such a cover.
3. **`P : PrincipalTraceDual C`** — *geometric input*: the trace dual
   `ω_X := Hom_{𝒪_{ℙ¹}}(π_*𝒪_X, ω_{ℙ¹})` is free of rank one on each chart (generators `η₀`,
   `η₁`, `prin0`, `prin1`), with ratio a unit `w` on the overlap (`ratio`; D4d-1's
   convention `dy ↦ x⁻² dx`). Then `ω = L_w`. Proved for `ℙ¹_R`, the Weierstrass family,
   every monogenic cover and hyperelliptic curves of every genus (`OmegaPrincipalInst`).
4. **`μ : MumfordIso R λ(𝒪) ⟨ω, ω⟩`** — *geometric input*: Mumford's isomorphism
   `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩`, which Deligne takes from Mumford in §9. Constructed on the branch
   only for `ℙ¹_R` (`p1Mumford`) and the Weierstrass family (`wMumMono`); a hypothesis otherwise
   (in particular for hyperelliptic curves of genus `≥ 2`). Its canonicity is not proved.
5. `G, G'` with `G G' = G' G = 1`: the rank-`n` vector bundle `E = E_G` of transition matrix
   `G ∈ GL_n(A₀₁)`, trivial on both charts (`P1Cover.vbun`). Data.

## What is constructed, not supplied

* `det RΓ(E) = (C.vbun G G' _ _).lam` (its own perfect model);
* `det E = L_{det G}` (`detBun`, via `topWedge_transition`);
* `ω = L_w` from `P` (`OmegaData.ofPrincipal`), with Serre duality induced by `Res ∘ Tr`;
* `I c²(E)` by (9.7.2) (`RR.ic2`);
* `⟨L, M⟩ = C.pr` (Deligne's pairing, D3b–D3d).

## Results

* **`drr_curve`**: 9.9(iii), `(det RΓ E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E ⊗ ω⁻¹⟩^6`
  (`rk E = n`, `drr_curve_rk`).
* `drr_curve_ii`, `drr_curve_i`: 9.9(ii), (i) in RR1's forms (rank-0 virtual bundle with
  `λ(v)` any line). `drr_curve_i` is line algebra once `det v = 𝒪` (no geometric input).
* `drr_curve_theta`: the theta form `(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R` for `S = L_s`, `s² = w`.
* **Hypothesis-free instances**: `drr_curve_P1` (`ℙ¹_R`, any rank), `drr_curve_weierstrass`
  (Weierstrass family, any rank). **With Mumford as the only hypothesis**: `drr_curve_hyp`
  (hyperelliptic, every genus, any rank).
-/

noncomputable section
open TensorProduct Module Polynomial LaurentPolynomial
universe u

namespace ArithCoh.Deligne

open RR RR.P1C

variable {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **Deligne–Riemann–Roch for curves (Theorem 9.9(iii), (9.9.1)), on a `P1Cover`.**

Hypotheses (see the module docstring):
* `R` nontrivial with connected `Spec R`;
* `C : P1Cover R`, a curve finite and locally free over `ℙ¹_R` in two charts;
* **`P : PrincipalTraceDual C`** (geometric input): the trace dual of `π_*𝒪_X` is principal on
  each chart with ratio `w` on the overlap; `ω := L_w`;
* **`μ : MumfordIso R λ(𝒪) ⟨ω,ω⟩`** (geometric input): Mumford's isomorphism;
* `G, G'`, `G G' = G' G = 1`: the rank-`n` bundle `E = E_G`.

Conclusion: `(det RΓ E)^{⊗12} ⊗ I c²(E)^{⊗12} ≃ ⟨ω,ω⟩^{⊗rk E} ⊗ ⟨det E, det E ⊗ ω⁻¹⟩^{⊗6}`, with
`det RΓ E`, `det E = L_{det G}`, `ω`, `I c²` and `⟨,⟩` all constructed. Serre duality is the one
induced by `Res ∘ Tr` (`traceDualOf_pairing`). -/
def drr_curve (C : P1Cover R) (P : PrincipalTraceDual C)
    (μ : MumfordIso R (C.L 1).lam (C.pr P.w P.w))
    {n : ℕ} (G G' : Matrix (Fin n) (Fin n) C.A01) (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    ⨂[R]^12 (C.vbun G G' hGG hG'G).lam ⊗[R]
        ⨂[R]^12 (ic2 R (C.vbun G G' hGG hG'G).lam (C.L 1).lam (C.detBun G G' hGG hG'G).lam
          (C.vbun G G' hGG hG'G).rk) ≃ₗ[R]
      ⨂[R]^(C.vbun G G' hGG hG'G).rk (C.pr P.w P.w) ⊗[R]
        ⨂[R]^6 (C.pr (C.detUnit G G' hGG hG'G) (C.detUnit G G' hGG hG'G * P.w⁻¹)) :=
  rr12Vec (OmegaData.ofPrincipal P) G G' hGG hG'G μ

/-- `rk E_G = n`. -/
theorem drr_curve_rk (C : P1Cover R) {n : ℕ} (G G' : Matrix (Fin n) (Fin n) C.A01)
    (hGG : G * G' = 1) (hG'G : G' * G = 1) : (C.vbun G G' hGG hG'G).rk = n :=
  C.vbun_rk G G' hGG hG'G

/-- **Theorem 9.9(ii)** (RR1's `rr2`) on a `P1Cover` with principal trace dual: for a rank-0
virtual bundle `v` with `λ(v) = LE` and `det v = L_t`,
`λ(v)^{⊗2} ⊗ I c²(v)^{⊗2} ≃ ⟨det v, det v ⊗ ω⁻¹⟩`. Input: `P` only (no Mumford). -/
def drr_curve_ii (C : P1Cover R) (P : PrincipalTraceDual C) (t : C.A01ˣ)
    {LE : Type u} [AddCommGroup LE] [Module R LE] [Module.Invertible R LE] :
    ⨂[R]^2 LE ⊗[R] ⨂[R]^2 (ic2 R LE (C.L 1).lam (C.L t).lam 0) ≃ₗ[R] C.pr t (t * P.w⁻¹) :=
  rr2 (var2Trace C (traceDualOf (OmegaData.ofPrincipal P) t)
    (traceDualOf (OmegaData.ofPrincipal P) 1))

/-- **Theorem 9.9(i)** (RR1's `rr1`): for a rank-0 virtual bundle with `det v = 𝒪`,
`λ(v) ⊗ I c²(v) ≃ R`, i.e. `det RΓ(v) ≃ I c²(v)⁻¹`. Line algebra: no geometric input. -/
def drr_curve_i (C : P1Cover R) {LE : Type u} [AddCommGroup LE] [Module R LE]
    [Module.Invertible R LE] :
    LE ⊗[R] ic2 R LE (C.L 1).lam (C.L 1).lam 0 ≃ₗ[R] R :=
  rr1 (LinearEquiv.refl R _)

/-- **The theta form** (`S = L_s`, `s² = w`, i.e. `S² ≅ ω`): `(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R`.
Inputs: `P` and Mumford `μ`. -/
def drr_curve_theta (C : P1Cover R) (P : PrincipalTraceDual C) {s : C.A01ˣ} (hs : s * s = P.w)
    (μ : MumfordIso R (C.L 1).lam (C.pr P.w P.w)) :
    ⨂[R]^4 (((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] (C.L 1).lam) ≃ₗ[R] R :=
  thetaOmega (OmegaData.ofPrincipal P) hs μ

variable (R) in
/-- **`drr_curve` on `ℙ¹_R`, any rank, no hypotheses**: `P = selfPrin` (proved),
`μ = p1Mumford` (MT2). -/
def drr_curve_P1 {n : ℕ} (G G' : Matrix (Fin n) (Fin n) (P1Cover.self : P1Cover R).A01)
    (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    ⨂[R]^12 ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).lam ⊗[R]
        ⨂[R]^12 (ic2 R ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).lam
          ((P1Cover.self : P1Cover R).L 1).lam
          ((P1Cover.self : P1Cover R).detBun G G' hGG hG'G).lam
          ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).rk) ≃ₗ[R]
      ⨂[R]^((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).rk ((P1Cover.self : P1Cover R).pr (selfPrin R).w (selfPrin R).w) ⊗[R]
        ⨂[R]^6 ((P1Cover.self : P1Cover R).pr ((P1Cover.self : P1Cover R).detUnit G G' hGG hG'G)
          ((P1Cover.self : P1Cover R).detUnit G G' hGG hG'G * (selfPrin R).w⁻¹)) :=
  drr_curve P1Cover.self (selfPrin R) P1Cover.p1Mumford G G' hGG hG'G

/-- **`drr_curve` for hyperelliptic curves `y² = f(x)` of every genus `g`, any rank**:
`P = hypPrin` (proved); **Mumford `μ` is the only hypothesis**. -/
def drr_curve_hyp (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2)
    (μ : MumfordIso R ((Mgc.hyp g f hf).cover.L 1).lam
      ((Mgc.hyp g f hf).cover.pr (Mgc.hypPrin g f hf).w (Mgc.hypPrin g f hf).w))
    {n : ℕ} (G G' : Matrix (Fin n) (Fin n) (Mgc.hyp g f hf).cover.A01)
    (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    ⨂[R]^12 ((Mgc.hyp g f hf).cover.vbun G G' hGG hG'G).lam ⊗[R]
        ⨂[R]^12 (ic2 R ((Mgc.hyp g f hf).cover.vbun G G' hGG hG'G).lam
          ((Mgc.hyp g f hf).cover.L 1).lam ((Mgc.hyp g f hf).cover.detBun G G' hGG hG'G).lam
          ((Mgc.hyp g f hf).cover.vbun G G' hGG hG'G).rk) ≃ₗ[R]
      ⨂[R]^((Mgc.hyp g f hf).cover.vbun G G' hGG hG'G).rk ((Mgc.hyp g f hf).cover.pr (Mgc.hypPrin g f hf).w (Mgc.hypPrin g f hf).w) ⊗[R]
        ⨂[R]^6 ((Mgc.hyp g f hf).cover.pr ((Mgc.hyp g f hf).cover.detUnit G G' hGG hG'G)
          ((Mgc.hyp g f hf).cover.detUnit G G' hGG hG'G * (Mgc.hypPrin g f hf).w⁻¹)) :=
  drr_curve (Mgc.hyp g f hf).cover (Mgc.hypPrin g f hf) μ G G' hGG hG'G

/-- **`drr_curve` for the Weierstrass family, any rank, no hypotheses**: `P = wPrin` (proved,
`ω = 𝒪`), `μ = wMumMono` (MT1/MG2, normalized by `Δ`). -/
def drr_curve_weierstrass {k : Type} [CommRing k] [Nontrivial k]
    [PreconnectedSpace (PrimeSpectrum k)] (W : WeierstrassCurve k) {n : ℕ}
    (G G' : Matrix (Fin n) (Fin n) (Mgc.wData W).cover.A01) (hGG : G * G' = 1)
    (hG'G : G' * G = 1) :
    ⨂[k]^12 ((Mgc.wData W).cover.vbun G G' hGG hG'G).lam ⊗[k]
        ⨂[k]^12 (ic2 k ((Mgc.wData W).cover.vbun G G' hGG hG'G).lam ((Mgc.wData W).cover.L 1).lam
          ((Mgc.wData W).cover.detBun G G' hGG hG'G).lam ((Mgc.wData W).cover.vbun G G' hGG hG'G).rk)
      ≃ₗ[k] ⨂[k]^((Mgc.wData W).cover.vbun G G' hGG hG'G).rk ((Mgc.wData W).cover.pr (Mgc.wPrin W).w (Mgc.wPrin W).w) ⊗[k]
        ⨂[k]^6 ((Mgc.wData W).cover.pr ((Mgc.wData W).cover.detUnit G G' hGG hG'G)
          ((Mgc.wData W).cover.detUnit G G' hGG hG'G * (Mgc.wPrin W).w⁻¹)) :=
  drr_curve (Mgc.wData W).cover (Mgc.wPrin W) (Mgc.wMumMono W) G G' hGG hG'G

end ArithCoh.Deligne
