import FaltingsModuliMinimal
import RequestProject.Deligne.FRR.C01Core
import RequestProject.Deligne.FRR.E09Node
import RequestProject.Deligne.FRR.E09NodeTate

/-! # Deligne imports C01C and E09N (`codex/mumford-branch`)

Producers (copied byte-identically):
* 3a47041c4 (C01C): `RequestProject/Deligne/FRR/C01Core.lean` (`frrC01_genus_of_adjunction`,
  `frrC01_no_exceptional`, `frrC01_exceptional_of_adjunction`, over any `AdditiveIntersection`).
* a4f727ab6 (E09N): `RequestProject/Deligne/FRR/{E09Node,E09NodeTate}.lean`
  (`frrNode_jacobian_thickness`, `frrNode_tate_thickness`).
  (E08C/E08F, 1376dfeef/3a47041c4, are consumed in `FaltingsTheorem7a`.)

Closed here: the "no exceptional curves" half of C01 on the moduli surface, from
`FaltingsModuliMinimal` (`faltingsModuliMinimal_no_exceptional`). The adjunction identity
`(D, D) + (D, K) = −2χ(O_D) log q_v` that `frrC01_genus_of_adjunction` consumes is not in the
tree, and no FRR Prop consumes the E09N node thickness yet: nothing else is closed.
-/

set_option autoImplicit false
open NumberField

namespace ArithCoh.Faltings.Noether

/-- **C01, no exceptional curves**: on a minimal `X`, no vertical prime `D` has
`(D, K_X) = −d·log q` with `d > 0`, `log q > 0`. -/
theorem faltingsModuliMinimal_no_exceptional {g : ℕ} (N : FaltingsModuliNormalization g)
    {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (hmin : FaltingsModuliMinimal N X) (D : RR.Prime X.C₀) (hD : (X.C₀.f D.1).asIdeal ≠ ⊥)
    (d : ℕ) (logq : ℝ) (hd : 0 < d) (hq : 0 < logq) :
    (faltingsModuliPairing N X).pair
        (ArithCoh.Faltings.Calculus.finitePrime (RR.Prime X.C₀) (InfinitePlace K) D)
        (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) ≠ -(d : ℝ) * logq :=
  fun hexc => ArithCoh.Deligne.FRR.frrC01_no_exceptional (faltingsModuliPairing N X) _ _ d logq
    hd hq (hmin D hD) hexc

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsModuliMinimal_no_exceptional
#print axioms ArithCoh.Deligne.FRR.frrC01_genus_of_adjunction
#print axioms ArithCoh.Deligne.FRR.frrC01_no_exceptional
#print axioms ArithCoh.Deligne.FRR.frrC01_exceptional_of_adjunction
#print axioms ArithCoh.Deligne.FRR.frrNode_jacobian_thickness
#print axioms ArithCoh.Deligne.FRR.frrNode_tate_thickness
