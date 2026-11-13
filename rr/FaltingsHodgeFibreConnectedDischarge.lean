import FaltingsHodgeFibre
import FaltingsRRActualDistinctPrimeMeeting
import RequestProject.Deligne.Noether.FibreChainForm

/-! # Discharge of `FaltingsHodgeFibreConnected` (Deligne session, worker wN)

`faltingsHodgeFibreConnected_of_geometricallyIrreducible`:
`GeometricallyIrreducible (genericFibreMap C) → FaltingsHodgeFibreConnected F`.

The geometry is `ArithCoh.Deligne.Noether.fibre_chain_of_geometricallyIrreducible`
(RequestProject/Deligne/Noether/FibreChainForm.lean, receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N13CF_chain_form.txt`): Zariski
connectedness of the closed fibres from `H⁰(X_K, 𝒪) = K`, the cover of `f⁻¹(v)` by the closures
of the vertical primes over `v`, and positivity of each meeting term (N13ML length `≥ 1`,
`#κ(x) ≥ 2`). This file only instantiates the abstract meeting support with the private
`actualRRDistinctPrimeMeeting_support` (its coe is `closure p ∩ closure q`) and the chart with
`actualRRStalkChart`; `actualRRDistinctPrimeFiniteIntersection` is then definitionally the sum of
`meetTerm` (`actualRRPrimeIdealAt C p x = closureIdealAt (actualRRStalkChart C x) … p.1`,
`surfacePointResidueCard C.X x = Nat.card κ(x)`).

UNCOMPILED in the Deligne worktree (the import closure of `FaltingsHodgeFibre`, 2079 modules,
does not fit on disk there); to be checked on `claude/gifted-allen-66nogn` after the drr merge
brings `RequestProject/Deligne/Noether/*`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction
local macro "meetingLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.Hodge

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X]
  {hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y)}
  {hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2}

/-- The private meeting support is `closure {p} ∩ closure {q}`. -/
theorem faltingsHodge_meetingSupport_coe (p q : RR.Prime C) (hpq : p ≠ q) :
    ((meetingLines% actualRRDistinctPrimeMeeting_support) C hdim p q hpq : Set C.X) =
      closure {p.1} ∩ closure {q.1} := by
  rw [(meetingLines% actualRRDistinctPrimeMeeting_support_coe) C hdim p q hpq]
  change Set.range (pullback.fst ((meetingLines% actualRRPrimeImmersion) C p)
      ((meetingLines% actualRRPrimeImmersion) C q) ≫
    (meetingLines% actualRRPrimeImmersion) C p) = _
  rw [Scheme.Pullback.range_fst_comp, (meetingLines% actualRRPrimeImmersion_range) C p,
    (meetingLines% actualRRPrimeImmersion_range) C q]

/-- **`FaltingsHodgeFibreConnected` from geometric irreducibility of the generic fibre.** -/
theorem faltingsHodgeFibreConnected_of_geometricallyIrreducible
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    FaltingsHodgeFibreConnected F := by
  haveI : GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) := hGI
  intro i j
  exact ArithCoh.Deligne.Noether.fibre_chain_of_geometricallyIrreducible C hdim v F.components
    F.mem_components (fun p q h => (meetingLines% actualRRDistinctPrimeMeeting_support) C hdim p q h)
    faltingsHodge_meetingSupport_coe (fun x => (intersectionLines% actualRRStalkChart) C x) i j

end ArithCoh.Faltings.Hodge
