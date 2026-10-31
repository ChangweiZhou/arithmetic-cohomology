import FaltingsIfaceModuli
import RequestProject.Siegel.KoecherFaltingsModuli
import RequestProject.Deligne.Noether.ThetaCharIface

/-! # Rows N05, N06, N07 closed by the Deligne session's Noether proofs

Imported byte-identically from `codex/mumford-branch` at `8f3770602`
(commits `76d94cbba` for N05/N06 and `2f8b2e401`/`2e4d68ad6` for N07):
* `ArithCoh.Faltings.Noether.faltingsModuliKoecherBounded_proof`,
  `ArithCoh.Faltings.Noether.faltingsModuliUnitConstant_proof`
  (`RequestProject/Siegel/KoecherFaltingsModuli.lean`), stated with verbatim copies
  `koecherFMSiegelSpace`, `koecherFMGammaTwo`, `koecherFMSiegelAct` of our
  `faltingsModuliSiegelSpace`, `faltingsModuliGammaTwo`, `faltingsModuliSiegelAct`;
* `ArithCoh.Deligne.Noether.faltingsModuliThetaCharacteristics_proof`
  (`RequestProject/Deligne/Noether/ThetaCharIface.lean`), stated with `HalfChar` and
  `HalfChar.dot` unfolded.
The consumer shapes of `rr/FaltingsIfaceModuli.lean` are closed by `exact`.
-/

set_option autoImplicit false

namespace ArithCoh.Faltings.Noether

/-- **N05** closed. -/
theorem faltingsModuliKoecherBounded (g : ℕ) : FaltingsModuliKoecherBounded g := by
  exact faltingsModuliKoecherBounded_proof g

/-- **N06** closed. -/
theorem faltingsModuliUnitConstant (g : ℕ) : FaltingsModuliUnitConstant g := by
  exact faltingsModuliUnitConstant_proof g

/-- **N07** (pointwise form) closed. -/
theorem faltingsModuliThetaCharacteristics (g : ℕ) : FaltingsModuliThetaCharacteristics g := by
  exact ArithCoh.Deligne.Noether.faltingsModuliThetaCharacteristics_proof g

end ArithCoh.Faltings.Noether

/-! ## Audit -/

#print axioms ArithCoh.Faltings.Noether.faltingsModuliKoecherBounded
#print axioms ArithCoh.Faltings.Noether.faltingsModuliUnitConstant
#print axioms ArithCoh.Faltings.Noether.faltingsModuliThetaCharacteristics
