import RequestProject.Deligne.MonogenicOmega
import RequestProject.Deligne.MumfordWeierstrass
import RequestProject.Deligne.VecBundleRR

/-!
# The Weierstrass family as a monogenic `P1Cover`; unconditional Theorem 9.9(iii) (worker D, MG2)

D4c-3's projection `π : E_W → ℙ¹` of the `y`-line, for any nontrivial commutative ring `k`.
* **`wData W : MonoData k`**: `F₀ = yPoly W` over `k[z]` (chart `D₊Y`, around `O`), `F₁ = zPoly W`
  over `k[y]` (chart `D₊Z`), `x = z⁻¹ x'` (`m = 1`), degree `3`; `hrel` is `yPoly_eval₂_root`.
  The cover's rings are **literally** `YRing W`, `ZRing W`, `OvRing W`, and `wData_rho0`,
  `wData_rho1` (`rfl`) identify its restrictions with `resY W`, `resZ W`.
* `wOmega W`: `OmegaData` with `Θ = Tr(·/∂_{x'} yPoly)` and `ω = L_1` (`w = x^{mn−2} = 1`).
* **`wLamMono W`**: `λ(𝒪)` of the cover `≃` Deligne's `λ(𝒪) = rrLamO (weierstrassData W)`.
  Both are perfect models of the same Čech complex (`wCover_cech`), compared by `modelIso`
  (canonical, independent of choices).
* `wMumMono W : MumfordIso k λ(𝒪) ⟨ω,ω⟩`: worker C's `wMumford` transported by `wLamMono`
  and `prOne` (`⟨𝒪,𝒪⟩ ≃ k`).
* **`wRR12Mono W t r`**, **`wRR12Vec W G G' …`**, **`wThetaMono W hs`**: Theorem 9.9(iii) (for an
  arbitrary line `λ(E)` with `det E = L_t`, resp. for worker B's actual rank-`n` bundle `E_G`)
  and the theta form, **with no hypotheses**, on the Weierstrass family over a connected base.

**Instance only** (Weierstrass family). Inherits `wMumford`'s normalization (section `↦ Δ`,
unique up to sign among base-change-compatible families, MT4).
-/

noncomputable section
open Polynomial LaurentPolynomial TensorProduct ArithCoh.UniversalWeierstrass

namespace ArithCoh.Deligne.Mgc

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **The Weierstrass family as a monogenic cover of the `y`-line** (D4c-3's projection):
`F₀ = yPoly` over `k[z]` (chart `D₊Y`, around `O`), `F₁ = zPoly` over `k[y]` (affine chart
`D₊Z`), `x = z⁻¹ x'` (`m = 1`), degree `3`. -/
def wData : MonoData k where
  n := 2
  m := 1
  F0 := yPoly W
  F1 := zPoly W
  hF0 := yPoly_monic W
  hF1 := zPoly_monic W
  hd0 := yPoly_natDegree W
  hd1 := zPoly_natDegree W
  hrel := yPoly_eval₂_root W

theorem wData_rho0 : (wData W).rho0 = resY W := rfl

theorem wData_rho1 : (wData W).rho1 = resZ W := rfl


/-- `ω = L_1`: `w = x^{mn−2} = x⁰`. -/
theorem wData_hw : ((1 : (wData W).A01ˣ) : (wData W).A01) =
    AdjoinRoot.of (ovP (wData W).F1) (T (2 - ((wData W).m : ℤ) * (wData W).n)) := by
  change (1 : (wData W).A01) = AdjoinRoot.of _ (T (2 - ((1 : ℕ) : ℤ) * (2 : ℕ)))
  norm_num [T_zero]

/-- `OmegaData` for the Weierstrass family: `Θ = Tr(·/∂_{x'} yPoly)`, `ω = L_1`. -/
def wOmega : RR.P1C.OmegaData (wData W).cover := (wData W).omega 1 (wData_hw W)

variable [PreconnectedSpace (PrimeSpectrum k)]

theorem wCover_cech (x : (wData W).cover.A0 × (wData W).cover.A1) :
    cech2 ((wData W).cover.L 1).r0 ((wData W).cover.L 1).r1 x =
      cech2 (SerreData.weierstrassData W).r0 (SerreData.weierstrassData W).r1 x := by
  rw [P1Cover.L_cech, Units.val_one, one_mul, cech2_apply]
  rfl

/-- **`λ(𝒪)` of the monogenic Weierstrass cover is Deligne's `λ(𝒪)` of `weierstrassData`**:
both are perfect models of the same Čech complex `YRing × ZRing → OvRing` (`ρ₀ = resY`,
`ρ₁ = resZ`), compared by `modelIso`. -/
def wLamMono : ((wData W).cover.L 1).lam ≃ₗ[k] RR.rrLamO (SerreData.weierstrassData W) :=
  haveI := ((wData W).cover.L 1).fP0
  haveI := ((wData W).cover.L 1).pP0
  modelIso (((LinearMap.ext (wCover_cech W)) : cech2 _ _ = _) ▸ ((wData W).cover.L 1).model)
    (SerreData.weierstrassData W).model ((wData W).cover.L 1).hP0
    (hasRank_of_basis (Pi.basisFun k _)) (SerreData.weierstrassData W).hP0
    (SerreData.weierstrassData W).hP1

/-- **Mumford on the monogenic Weierstrass cover**: `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩ = ⟨𝒪, 𝒪⟩`,
worker C's `wMumford` transported by `wLamMono` and `prOne`. -/
def wMumMono : RR.MumfordIso k ((wData W).cover.L 1).lam
    ((wData W).cover.pr (wOmega W).w (wOmega W).w) :=
  (RR.powCongr 12 (wLamMono W)).trans ((RR.wMumford W).trans ((wData W).cover.prOne 1).symm)


/-- **Theorem 9.9(iii) for the Weierstrass family, unconditional**, `ω` the trace dual: for
`det E = L_t` (any chart-trivial `t`), `λ(E) = LE` of rank `r`,
`λ(E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω,ω⟩^r ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6`. -/
def wRR12Mono (t : (wData W).cover.A01ˣ) {LE : Type} [AddCommGroup LE] [Module k LE]
    [Module.Invertible k LE] (r : ℕ) :
    ⨂[k]^12 LE ⊗[k] ⨂[k]^12 (RR.ic2 k LE ((wData W).cover.L 1).lam ((wData W).cover.L t).lam r)
      ≃ₗ[k] ⨂[k]^r ((wData W).cover.pr (wOmega W).w (wOmega W).w) ⊗[k]
        ⨂[k]^6 ((wData W).cover.pr t (t * (wOmega W).w⁻¹)) :=
  RR.P1C.rr12Omega (wOmega W) t r (wMumMono W)

/-- **Theorem 9.9(iii) for every rank-`n` chart bundle `E_G` on the Weierstrass family, with
no hypotheses**: worker B's `rr12Vec` with `wOmega` and `wMumMono`. -/
def wRR12Vec {n : ℕ} (G G' : Matrix (Fin n) (Fin n) (wData W).cover.A01) (hGG : G * G' = 1)
    (hG'G : G' * G = 1) :
    ⨂[k]^12 ((wData W).cover.vbun G G' hGG hG'G).lam ⊗[k]
        ⨂[k]^12 (RR.ic2 k ((wData W).cover.vbun G G' hGG hG'G).lam ((wData W).cover.L 1).lam
          ((wData W).cover.detBun G G' hGG hG'G).lam ((wData W).cover.vbun G G' hGG hG'G).rk)
      ≃ₗ[k] ⨂[k]^n ((wData W).cover.pr (wOmega W).w (wOmega W).w) ⊗[k]
        ⨂[k]^6 ((wData W).cover.pr ((wData W).cover.detUnit G G' hGG hG'G)
          ((wData W).cover.detUnit G G' hGG hG'G * (wOmega W).w⁻¹)) :=
  RR.P1C.rr12Vec (wOmega W) G G' hGG hG'G (wMumMono W)

/-- **The theta form for the Weierstrass family, unconditional**, `S = L_s`, `s² = 1`
(`S² ≅ ω = 𝒪`). -/
def wThetaMono {s : (wData W).cover.A01ˣ} (hs : s * s = (wOmega W).w) :
    ⨂[k]^4 ((((wData W).cover.L s).lam ⊗[k] ((wData W).cover.L s).lam) ⊗[k]
      ((wData W).cover.L 1).lam) ≃ₗ[k] k :=
  RR.P1C.thetaOmega (wOmega W) hs (wMumMono W)

end ArithCoh.Deligne.Mgc
