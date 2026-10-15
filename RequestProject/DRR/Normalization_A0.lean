module

public import RequestProject.Archimedean.DeligneConstant_Lemma3
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma5

/-!
# Gap-4 — normalization: the a(0)/a(g) spectral form (proved)

* `a0_sign_bridge` — the Wentworth-stream `a(0)` is the negation of the
  Deligne-constant-stream Jorgenson `a(0)` (sign ledger, proved);
* `ag_spectral_normalization` — `a(g)` in closed spectral form from the
  named `A0SpectralData`: `a(g) = (1−g)·(−(6·c_{Δ,Ar} + 4·log(2π)))`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean
open ArithCoh.Archimedean.DeligneConstant
open ArithCoh.Archimedean.WentworthConstants

namespace ArithCoh.DRR.Isometry

/-- **Sign bridge.** The Wentworth-stream `a(0)` negates the
    Deligne-constant-stream Jorgenson `a(0)`, by unfolding both
    definitions. -/
theorem a0_sign_bridge (C : WentworthConstants) :
    C.wc_a0 = -wentworthJorgensonA0 C.zetaPrimeNegOne := by
  unfold WentworthConstants.wc_a0 wentworthJorgensonA0
  ring

/-- **Spectral normalization of a(g).** From the named `A0SpectralData`
    (Theorem 6.3's analytic content): `a(g)` is pinned in closed form.
    This is the normalization formula feeding the metric side. -/
theorem ag_spectral_normalization (C : WentworthConstants)
    (S : A0SpectralData C.zetaPrimeNegOne) :
    C.wc_ag
      = (1 - (C.g : ℝ)) * (-(6 * S.cAr + 4 * Real.log (2 * Real.pi))) := by
  have hag : C.wc_ag = (1 - (C.g : ℝ)) * C.wc_a0 := rfl
  have hbridge := a0_sign_bridge C
  have ha0 := a0_via_cAr C.zetaPrimeNegOne S
  rw [hag, hbridge, ha0]

end ArithCoh.DRR.Isometry
