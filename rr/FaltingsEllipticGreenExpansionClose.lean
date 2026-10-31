import RequestProject.Faltings.Support.GreenExpansion

/-! # E07: the printed Fourier expansion of the torus Green function (p. 418)

Closed by the Jorgenson session's `faltingsEllipticPrintedGreenExpansion_of_im_pos`
(jorgenson/branch 15fd0714d, imported byte-identically). -/

open ArithCoh.Faltings.Elliptic

theorem ArithCoh.Faltings.Elliptic.faltingsEllipticPrintedGreenExpansion_holds {τ : ℂ}
    (hτ : 0 < τ.im) : FaltingsEllipticPrintedGreenExpansion τ :=
  ArithCoh.Faltings.Support.faltingsEllipticPrintedGreenExpansion_of_im_pos hτ

#print axioms ArithCoh.Faltings.Elliptic.faltingsEllipticPrintedGreenExpansion_holds
