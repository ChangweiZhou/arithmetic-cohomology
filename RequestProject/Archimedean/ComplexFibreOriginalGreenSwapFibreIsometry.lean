import RequestProject.Archimedean.ComplexFibreOriginalGreenDualNormUniqueness
import RequestProject.Archimedean.ComplexFibreGreenReciprocity
import RequestProject.RelativeCanonical.SectionCartierDualGreenOffPoleNorm

/-!
# Faltings Theorem 1: canonical order-swap on genuine Green point fibres

For original distinct complex points p,q, the constructed
dual sheaf fibres O(p)|_q and O(q)|_p carry genuinely different
line-bundle carriers. However each has an intrinsic canonical
section and an independently proved coordinate equivalence with ℂ.
Consequently there is a CANONICAL complex-linear equivalence
between those actual original fibres matching their canonical
sections, not a chosen arbitrary scalar frame.

The existing original normalized Green reciprocity
G(p,q)=G(q,p) and the proved scalar-homogeneous intrinsic
point-fibre norm formula imply this exact equivalence is
ISOMETRIC for EVERY original fibre vector.

This is the two-point off-diagonal geometric metric reciprocity
needed for adjacent-swap determinant insertion. It does not
prove the coincident-point jet/residue case, the full
determinant insertion square, theta descent or the global
canonical Bergman area normalization.

Source only: no Lean/Lake/CI/kernel certification.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The CANONICAL geometric swap equivalence between original
off-pole O(p)|q and O(q)|p, sending canonical-section coordinate
one to coordinate one. Not an identification of their schemes
or an arbitrary choice of unit frame. -/
noncomputable def complexFibreOriginalGreenOffPoleSwapEquiv
    (p q : ComplexRationalPoint C σ) (hne : p ≠ q) :
    GeometricComplexPointFibre (dual p.val.ker.toModules) q.val ≃ₗ[ℂ]
      GeometricComplexPointFibre (dual q.val.ker.toModules) p.val := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let cpq := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h).symm)
  let cqp := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) q.val p.val q.property p.property
    (fun h => hne (Subtype.ext h))
  exact cpq.trans cqp.symm

/-- The original canonical section of O(p)|q is sent to
the actual original canonical section of O(q)|p.
Both intrinsic off-pole coordinates equal one, so the
result is derived with no unidentified unit factor. -/
theorem complexFibreOriginalGreenOffPoleSwapEquiv_canonical
    (p q : ComplexRationalPoint C σ) (hne : p ≠ q) :
    complexFibreOriginalGreenOffPoleSwapEquiv
        C σ hSmooth P A hConnected p q hne
        (cartierCanonicalDualPoint p.val.ker q.val) =
      cartierCanonicalDualPoint q.val.ker p.val := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let cpq := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h).symm)
  let cqp := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) q.val p.val q.property p.property
    (fun h => hne (Subtype.ext h))
  apply cqp.injective
  change cqp (cqp.symm (cpq (cartierCanonicalDualPoint p.val.ker q.val))) =
    cqp (cartierCanonicalDualPoint q.val.ker p.val)
  rw [cqp.apply_symm_apply,
    sectionCartierDualOffPoleCoordinate_canonical,
    sectionCartierDualOffPoleCoordinate_canonical]

/-- The SAME original Green-swap equivalence is an isometry
on ALL true O(p)|q vectors, not only on their canonical sections.

The proof uses source-level fibre norm uniqueness and the
ORIGINAL normalized Green reciprocity, retaining the actual
smooth complex curve and point sheaf carriers. -/
theorem complexFibreOriginalGreenOffPoleSwapEquiv_norm
    (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
    (v : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :
    letI := complexFibreOriginalOffPoleGreenDualCore
      C σ hSmooth P A hConnected p q (Ne.symm hne)
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI := complexFibreOriginalOffPoleGreenDualCore
      C σ hSmooth P A hConnected q p hne
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual q.val.ker.toModules) p.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖complexFibreOriginalGreenOffPoleSwapEquiv
        C σ hSmooth P A hConnected p q hne v‖ = ‖v‖ := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI := complexFibreOriginalOffPoleGreenDualCore
    C σ hSmooth P A hConnected p q (Ne.symm hne)
  letI : NormedAddCommGroup
      (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI := complexFibreOriginalOffPoleGreenDualCore
    C σ hSmooth P A hConnected q p hne
  letI : NormedAddCommGroup
      (GeometricComplexPointFibre (dual q.val.ker.toModules) p.val) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let cpq := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h).symm)
  let cqp := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) q.val p.val q.property p.property
    (fun h => hne (Subtype.ext h))
  let e := complexFibreOriginalGreenOffPoleSwapEquiv
    C σ hSmooth P A hConnected p q hne
  have hcoordinates : cqp (e v) = cpq v := by
    change cqp (cqp.symm (cpq v)) = cpq v
    exact cqp.apply_symm_apply _
  have hP : ‖v‖ =
      ‖cpq v‖ *
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q := by
    apply complexFibreOriginalOffPoleGreenNorm_forced
      C σ hSmooth P A hConnected p q (Ne.symm hne)
      (fun x => ‖x‖)
    · intro a x
      exact norm_smul a x
    · exact complexFibreOriginalOffPoleGreenDualCore_canonical_norm
        C σ hSmooth P A hConnected p q (Ne.symm hne)
  have hQ :
      ‖e v‖ =
        ‖cqp (e v)‖ *
          complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p := by
    apply complexFibreOriginalOffPoleGreenNorm_forced
      C σ hSmooth P A hConnected q p hne
      (fun x => ‖x‖)
    · intro a x
      exact norm_smul a x
    · exact complexFibreOriginalOffPoleGreenDualCore_canonical_norm
        C σ hSmooth P A hConnected q p hne
  calc
    ‖e v‖ =
        ‖cqp (e v)‖ *
          complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p := hQ
    _ = ‖cpq v‖ *
          complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q := by
      rw [hcoordinates,
        ← complexFibreMultiplicativeGreen_reciprocity
          C σ hSmooth P A hConnected p q]
    _ = ‖v‖ := hP.symm

end ArithCoh.Archimedean
