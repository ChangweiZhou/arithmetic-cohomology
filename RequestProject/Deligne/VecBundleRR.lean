import RequestProject.Deligne.VecBundleP1
import RequestProject.Deligne.RRSelf

/-!
# Theorem 9.9(iii) for actual vector bundles on a `P1Cover` (§9 inputs, B6c)

For the rank-`n` bundle `E_G` of transition `G ∈ GL_n(A₀₁)` (`P1Cover.vbun`), with
`λ(E) := E_G.lam` (its own perfect model) and `det E := L_{det G}` (`P1Cover.detBun`,
constructed, see `topWedge_transition`), not supplied:

* **`rr12Vec Ω G G' h h' μ`**: `λ(E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω,ω⟩^n ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6`,
  from worker A's `rr12Omega` (`ω` the chart-trivial trace dual, `OmegaData`), Mumford `μ`.
* **`rr12VecP1 G G' h h'`**: on `ℙ¹_R` (`P1Cover.self`, `selfOmega`, `p1Mumford`), **with no
  hypotheses**, for every rank-`n` chart bundle `E_G` on `ℙ¹_R`.

General over a connected base; the `ℙ¹_R` result is the instance.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.P1C

variable {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **Theorem 9.9(iii) for the vector bundle `E_G`** on a `P1Cover` with chart-trivial trace dual
`ω`: `λ(E)` is `E_G`'s own determinant of cohomology and `det E = L_{det G}` is constructed. -/
def rr12Vec {C : P1Cover R} (Ω : OmegaData C) {n : ℕ} (G G' : Matrix (Fin n) (Fin n) C.A01)
    (hGG : G * G' = 1) (hG'G : G' * G = 1) (μ : MumfordIso R (C.L 1).lam (C.pr Ω.w Ω.w)) :
    ⨂[R]^12 (C.vbun G G' hGG hG'G).lam ⊗[R]
        ⨂[R]^12 (ic2 R (C.vbun G G' hGG hG'G).lam (C.L 1).lam (C.detBun G G' hGG hG'G).lam
          (C.vbun G G' hGG hG'G).rk) ≃ₗ[R]
      ⨂[R]^n (C.pr Ω.w Ω.w) ⊗[R]
        ⨂[R]^6 (C.pr (C.detUnit G G' hGG hG'G) (C.detUnit G G' hGG hG'G * Ω.w⁻¹)) :=
  rr12Omega Ω (C.detUnit G G' hGG hG'G) n μ

/-- **Theorem 9.9(iii) for every rank-`n` chart bundle on `ℙ¹_R`, with no hypotheses.** -/
def rr12VecP1 {n : ℕ} (G G' : Matrix (Fin n) (Fin n) (P1Cover.self : P1Cover R).A01)
    (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    ⨂[R]^12 ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).lam ⊗[R]
        ⨂[R]^12 (ic2 R ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).lam
          ((P1Cover.self : P1Cover R).L 1).lam
          ((P1Cover.self : P1Cover R).detBun G G' hGG hG'G).lam
          ((P1Cover.self : P1Cover R).vbun G G' hGG hG'G).rk) ≃ₗ[R]
      ⨂[R]^n ((P1Cover.self : P1Cover R).pr (selfOmega R).w (selfOmega R).w) ⊗[R]
        ⨂[R]^6 ((P1Cover.self : P1Cover R).pr ((P1Cover.self : P1Cover R).detUnit G G' hGG hG'G)
          ((P1Cover.self : P1Cover R).detUnit G G' hGG hG'G * (selfOmega R).w⁻¹)) :=
  rr12P1Line R ((P1Cover.self : P1Cover R).detUnit G G' hGG hG'G) n

end ArithCoh.Deligne.RR.P1C
