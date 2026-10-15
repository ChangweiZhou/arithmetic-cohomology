import RequestProject.Jorgenson.ForwardOriginalEllipticResidualLambertCore

open ArithCoh.Jorgenson.ForwardElliptic

#check ArithCoh.Jorgenson.ForwardElliptic.originalEllipticRowResidual_eq_lambert
#check ArithCoh.Jorgenson.ForwardElliptic.originalIntegerSpectralRowResidual_one_eq_ellipticRow

example (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    originalIntegerSpectralRowResidual a b 1 m =
      (2 * Real.pi / b) *
        ((originalEllipticNome a b ^ (m + 1) /
            (1 - originalEllipticNome a b ^ (m + 1))) /
          (((m + 1 : ℕ) : ℂ))).re :=
  (originalIntegerSpectralRowResidual_one_eq_ellipticRow a b hb m).trans
    (originalEllipticRowResidual_eq_lambert a b hb m)

#print axioms ArithCoh.Jorgenson.ForwardElliptic.originalEllipticRowResidual_eq_lambert
#print axioms ArithCoh.Jorgenson.ForwardElliptic.originalIntegerSpectralRowResidual_one_eq_ellipticRow
