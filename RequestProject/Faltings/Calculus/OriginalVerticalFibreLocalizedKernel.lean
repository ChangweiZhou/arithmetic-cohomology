import RequestProject.Faltings.Calculus.OriginalVerticalFibreSectionKernel
import RequestProject.Faltings.Calculus.ForwardVerticalAffineOpenKernel
import Mathlib.RingTheory.Localization.Algebra

/-!
# Faltings §2 — localizing the REAL vertical fibre-section kernel

The preceding original geometric fibre construction proves
  ker(Γ(E,O) → Γ(E_v,O)) = v · Γ(E,O)
for the actual finite horizontal Cartier divisor E and an actual
nonzero Dedekind base prime v.

The local H×V intersection multiplicity, however, is a length
over the ORIGINAL surface stalk at a point of E_v. A global
section kernel is not yet the requisite stalk kernel.

We now localize the EXACT ORIGINAL Γ map at an arbitrary genuine
prime of Γ(E,O), and prove the kernel after localization is
precisely the localization of the original vertical ideal.
The substantial algebraic input is the pinned
`IsLocalization.ker_map`: localization commutes with kernels.
Its codomain is localized at the mapped multiplicative set,
not an artificially selected residue ring.

This discharges a strict affine-to-local ALGEBRA step without
postulating a quotient length, assuming a local intersection
formula, or confusing global and stalk support.

Still required: identify this particular localized target
with the stalk of the genuine scheme fibre E_v at the
corresponding original point and transport the vertical
surface-stalk ideal across E.ι. That geometric comparison
is deliberately not an input disguised as the conclusion.

Uncompiled Lean candidate; no Lean/Lake/CI/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Localization commutes with the kernel of the ORIGINAL
vertical-fibre section restriction, for ANY prime q of the
genuine finite horizontal Cartier coordinate ring Γ(E,O).

The target multiplicative set is the actual image of
q.asIdeal.primeCompl under that same geometric section map,
not a separately chosen local scheme.

This is the nonconditional algebraic part of the missing
affine-to-stalk kernel identity. -/
theorem originalVerticalFibreSection_localized_kernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (q : PrimeSpectrum (Γ(E.D, ⊤))) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    let B := Γ(E.D, ⊤)
    let F := Γ((E.ι ≫ C.f).fiber s, ⊤)
    let g : B →+* F := ((E.ι ≫ C.f).fiberι s).appTop.hom
    let M : Submonoid B := q.asIdeal.primeCompl
    let T : Submonoid F := Submonoid.map g M
    RingHom.ker (IsLocalization.map (Localization T) g M.le_comap_map) =
      (RingHom.ker g).map (algebraMap B (Localization M)) := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  let B := Γ(E.D, ⊤)
  let F := Γ((E.ι ≫ C.f).fiber s, ⊤)
  let g : B →+* F := ((E.ι ≫ C.f).fiberι s).appTop.hom
  let M : Submonoid B := q.asIdeal.primeCompl
  let T : Submonoid F := Submonoid.map g M
  exact IsLocalization.ker_map (Q := Localization T) g rfl

/-- Specialize the localized kernel to the SAME original
number-field residue ideal as in the nonlocal theorem.
The new target is a localization of the true original
scheme-fibre regular-section ring, not a formal `B/vB`
introduced in place of the original geometry. -/
theorem originalVerticalFibreSection_localized_basePrime
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (q : PrimeSpectrum (Γ(E.D, ⊤))) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    let B := Γ(E.D, ⊤)
    let F := Γ((E.ι ≫ C.f).fiber s, ⊤)
    let g : B →+* F := ((E.ι ≫ C.f).fiberι s).appTop.hom
    let M : Submonoid B := q.asIdeal.primeCompl
    let T : Submonoid F := Submonoid.map g M
    RingHom.ker (IsLocalization.map (Localization T) g M.le_comap_map) =
      ((RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
          (E.ι ≫ C.f).appTop.hom).map (algebraMap B (Localization M)) := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  let B := Γ(E.D, ⊤)
  let F := Γ((E.ι ≫ C.f).fiber s, ⊤)
  let g : B →+* F := ((E.ι ≫ C.f).fiberι s).appTop.hom
  let M : Submonoid B := q.asIdeal.primeCompl
  let T : Submonoid F := Submonoid.map g M
  calc
    RingHom.ker (IsLocalization.map (Localization T) g M.le_comap_map) =
      (RingHom.ker g).map (algebraMap B (Localization M)) :=
        originalVerticalFibreSection_localized_kernel C E v q
    _ = ((RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
          (E.ι ≫ C.f).appTop.hom).map (algebraMap B (Localization M)) := by
      rw [originalVerticalFibreSection_kernel C.f E v]

end ArithCoh.Faltings.Calculus
