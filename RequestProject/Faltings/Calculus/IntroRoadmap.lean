module

public import RequestProject.Faltings.Calculus.IntroRoadmap_Inputs
public import RequestProject.Faltings.Calculus.IntroRoadmap_ClaimsAB
public import RequestProject.Faltings.Calculus.IntroRoadmap_ClaimsCD

/-!
# Faltings "Calculus on Arithmetic Surfaces" — §1 roadmap assembly

Thin assembly bundling the §1 claims (a)–(d) as the checklist the later
sections discharge.

Plan of the paper (§1): "First we review Arakelov's work, and use this as
an opportunity to introduce notations. Then we present the necessary
analysis at the infinite places. After that, we prove the Riemann-Roch and
Hodge index theorems and Noether's formula. Finally we make the theory
rather explicit for elliptic curves, and we end by some applications of
Arakelov's zeta-function."

Section map:

| § | Content | Discharges |
|---|---------|------------|
| 2 | Review of Arakelov's work | `ArithmeticSurface`, `ArakelovSetup` |
| 3 | Analysis at infinite places (Thm 1–2) | admissible metrics, volume bound |
| 4 | Riemann–Roch (Thm 3) | `rr`, `volComp`, `h1van` |
| 5 | Hodge index (Thm 4) | `hodge_a`–`hodge_e`, `hodge_sig` |
| 6 | Noether's formula | `noetherFormula`, `discDist` |
| 7 | Elliptic curves (explicit) | `discDist` explicit, `omegaPos` |
| 8 | Zeta-functions | applications of `rr` |
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable (X : ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- The §1 roadmap checklist: the four claims (a)–(d) with their named
inputs. Later sections (§§2–8) inhabit each claim field:
(a) Riemann–Roch → §4; (b) Hodge index → §5; (c) Noether → §6;
(d) positivity of `ω_X` → §7 (Minkowski). -/
public structure FaltingsRoadmap where
  cohom : CohomVolumeData X Div S
  vols : VolumeData X Div
  fibres : FibreData X Div
  theta : ThetaData X Div
  noether : NoetherData X Div
  rr : ClaimRiemannRoch X Div S cohom
  volComp : ClaimVolumeComparison X Div S cohom vols
  h1van : ClaimH1Vanishing X Div S cohom
  hodge_a : ClaimHodgeA X Div S fibres
  hodge_b : ClaimHodgeB X Div S fibres
  hodge_c : ClaimHodgeC X Div S fibres
  hodge_sig : ClaimHodgeSignature X Div S fibres
  hodge_e : ClaimHodgeE X Div S fibres
  noetherFormula : ClaimNoether X Div S noether
  discDist : ClaimDiscDistance X Div noether
  omegaPos : ClaimOmegaPos X Div S

end ArithCoh.Faltings.Calculus.Formal
