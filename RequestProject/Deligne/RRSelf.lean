import RequestProject.Deligne.RROmega
import RequestProject.Deligne.MumfordP1

/-!
# `OmegaData` for `ℙ¹_R` over itself; Theorem 9.9 and the theta form on `ℙ¹_R`

* **`selfOmega`**: the sanity instance of `OmegaData` on `P1Cover.self` (degree 1). It has
  `Θ = id`, `c₀ = c₁ = funUnique`, and `ω = L_{x⁻²}`, which is worker C's `sθ · sθ`. This
  matches D4d-1's `dualM 1 = x⁻² · 1`. So the structure is satisfiable.
* **`rr12P1Line`**: Theorem 9.9(iii) on `ℙ¹_R` (connected nontrivial `R`) with **no
  hypotheses**: `rr12Omega selfOmega` with C's `p1Mumford`.
* **`thetaP1Line`**: the theta form on `ℙ¹_R`, `θ = 𝒪(−1)`, with no hypotheses. It discharges
  the `νS` of C's `p1ThetaMumford`.

**Instance only** (`ℙ¹_R`). It inherits C's caveat that `p1Mumford` is built from the
standard trivializations and is not proved equal to Mumford's canonical isomorphism. `λ(E)` is
an arbitrary invertible line here; B's bundle `λ(E)` can be supplied.
-/

noncomputable section
open TensorProduct Module Polynomial LaurentPolynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C

variable (R : Type u) [CommRing R]

/-- **`ω_{ℙ¹}` as the trace dual of `π_*𝒪` for `ℙ¹_R` over itself**: `Θ = id`, `ω = L_{x⁻²}`
(worker C's `sθ · sθ`, `sθ = x⁻¹`). -/
def selfOmega : OmegaData (P1Cover.self : P1Cover R) where
  w := P1Cover.sθ R * P1Cover.sθ R
  Θ := LinearMap.id
  hΘ a := by
    simp [P1Cover.self, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  bij := by
    have h : (LinearMap.pi fun i : Fin 1 => (LinearMap.id : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]) ∘ₗ
        LinearMap.mulRight R ((P1Cover.self : P1Cover R).e01.symm (Pi.single i 1))) =
        (LinearEquiv.funUnique (Fin 1) R R[T;T⁻¹]).symm.toLinearMap := by
      ext z i
      rw [Subsingleton.elim i 0]
      simp [P1Cover.self]
    have hb := (LinearEquiv.funUnique (Fin 1) R R[T;T⁻¹]).symm.bijective
    rw [← LinearEquiv.coe_coe, ← h] at hb
    exact hb
  c0 := LinearEquiv.funUnique (Fin 1) R R[X]
  h0 n := by
    funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    simp [P1Cover.self, iA_apply, Polynomial.toLaurentAlg_apply]
  c1 := LinearEquiv.funUnique (Fin 1) R R[X]
  h1 n := by
    funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    simp [P1Cover.self, rB_apply, iI_apply, dualM, Polynomial.toLaurentAlg_apply, P1Cover.sθ,
      P1Cover.xU, mulVec, dotProduct, Matrix.one_apply, smul_eq_mul]
    rw [← T_add, mul_comm]
    norm_num

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **Theorem 9.9(iii) on `ℙ¹_R` with no hypotheses**: `rr12Omega` for `selfOmega` with worker
C's genus-0 Mumford `p1Mumford`. For a vector bundle with `λ(E) = LE`, rank `r`,
`det E = L_t`: `λ(E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω,ω⟩^r ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6`. -/
def rr12P1Line (t : (P1Cover.self : P1Cover R).A01ˣ)
    {LE : Type u} [AddCommGroup LE] [Module R LE] [Module.Invertible R LE] (r : ℕ) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (ic2 R LE ((P1Cover.self : P1Cover R).L 1).lam
        ((P1Cover.self : P1Cover R).L t).lam r) ≃ₗ[R]
      ⨂[R]^r ((P1Cover.self : P1Cover R).pr (selfOmega R).w (selfOmega R).w) ⊗[R]
        ⨂[R]^6 ((P1Cover.self : P1Cover R).pr t (t * (selfOmega R).w⁻¹)) :=
  rr12Omega (selfOmega R) t r P1Cover.p1Mumford

/-- **Theta form on `ℙ¹_R` with no hypotheses** (`θ = 𝒪(−1)`): `thetaOmega` with
`p1Mumford`; it discharges the `νS` of worker C's `p1ThetaMumford`. -/
def thetaP1Line :
    ⨂[R]^4 ((((P1Cover.self : P1Cover R).L (P1Cover.sθ R)).lam ⊗[R]
        ((P1Cover.self : P1Cover R).L (P1Cover.sθ R)).lam) ⊗[R]
      ((P1Cover.self : P1Cover R).L 1).lam) ≃ₗ[R] R :=
  thetaOmega (selfOmega R) (s := P1Cover.sθ R) rfl P1Cover.p1Mumford

end ArithCoh.Deligne.RR.P1C
