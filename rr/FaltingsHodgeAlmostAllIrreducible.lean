import FaltingsHodgeIndexInput                 -- `FaltingsHodgeAlmostAllIrreducible`
import FaltingsHodgeFibreConnectedDischarge    -- `faltingsHodgeFibreConnected_of_geometricallyIrreducible`
import FaltingsRRFibreDivisorHodge             -- `RR.actualRRFibreHodgeInput`
import FaltingsIfaceMumford                    -- `faltingsNoetherFibreSingularSet`
import RequestProject.Deligne.Noether.NodeFibreSingular

/-! # `FaltingsHodgeAlmostAllIrreducible` from finiteness of the singular places (worker wF2)

FRR names at gifted-allen 152785fc7 (rr/FaltingsHodgeIndexInput.lean:218).
**`faltingsHodgeAlmostAllIrreducible_of_singular_finite X hfin`**: if only finitely many closed fibres
`X_v` have a singular closed point (`(faltingsNoetherFibreSingularSet X.C₀ v).Nonempty`), then all
but finitely many fibres are irreducible. No other hypothesis: `FaltingsModuliSurface` provides
`integral`, `dim ≤ 2` and `geomIrred`, which is what is used.

Proof. Let `p ≠ q` be vertical primes over `v`. With `F = RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim v`
(components = all vertical primes over `v`), FRR's connectedness
`faltingsHodgeFibreConnected_of_geometricallyIrreducible F X.geomIrred` gives a chain from `p` to `q`;
its first step `p ≠ c` has `0 < actualRRDistinctPrimeFiniteIntersection p c`, so the meeting support
is nonempty: some `x ∈ closure {p} ∩ closure {c}` (`faltingsHodge_meetingSupport_coe`). `x` lies over
`v` (`faltingsHodge_place_of_mem_closure`), so `x = fiberι y` (`Scheme.Hom.range_fiberι`), and `y` is a
singular point of `X_v` (Deligne `meet_mem_fibreSingularSet`, compiled on `codex/mumford-branch`).

What FRR's structure does NOT provide, and is OPEN: `hfin` itself (smooth generic fibre ⇒ smooth
over a dense open of `Spec 𝓞_K`). This is the same item as N12-F "finiteness of the nodal places"
(docs/FALTINGS_NOETHER_MODULI_ROWS.md): openness of the smooth locus (Mathlib
`Scheme.Hom.isOpen_smoothLocus`), generic fibre ⊆ smooth locus (flatness + Mathlib
`Algebra.IsSmoothAt.of_formallySmooth_fiber`), properness of `X → Spec 𝓞_K` (image of the closed
non-smooth locus is closed and misses the generic point, hence finite), and smooth ⇒ regular fibre
stalk (N12F1 `n12_regular_fibre_of_formallySmooth`, needs its test algebra).

Ported from origin/codex/mumford-branch abac2dc6a (docs/consumer_patches/); compiles unchanged.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
local macro "irrMeetingLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.HodgeIndex

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- Two distinct vertical primes over `v` force a singular closed point of `X_v`. -/
theorem faltingsHodgeAI_singular_of_ne (v : HeightOneSpectrum (𝓞 K)) (p q : RR.Prime X.C₀)
    (hp : (X.C₀.f p.1).asIdeal = v.asIdeal) (hq : (X.C₀.f q.1).asIdeal = v.asIdeal) (hpq : p ≠ q) :
    (faltingsNoetherFibreSingularSet X.C₀ v).Nonempty := by
  let F := RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim v
  have hconn := faltingsHodgeFibreConnected_of_geometricallyIrreducible F X.geomIrred
  have hpF : p ∈ F.components := (F.mem_components p).mpr hp
  have hqF : q ∈ F.components := (F.mem_components q).mpr hq
  rcases (hconn ⟨p, hpF⟩ ⟨q, hqF⟩).cases_head with h | ⟨c, ⟨hpc, hpos⟩, -⟩
  · exact absurd (congrArg Subtype.val h) hpq
  have hc : (X.C₀.f c.1.1).asIdeal = v.asIdeal := (F.mem_components c.1).mp c.2
  -- a point of the meeting support
  have hne : ((irrMeetingLines% actualRRDistinctPrimeMeeting_support) X.C₀ X.dim p c.1 hpc).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    unfold actualRRDistinctPrimeFiniteIntersection at hpos
    rw [h0, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ closure {p.1} ∩ closure {c.1.1} := by
    rw [← faltingsHodge_meetingSupport_coe p c.1 hpc]; exact hx
  have hpv : (X.C₀.f p.1).asIdeal ≠ ⊥ := by rw [hp]; exact v.ne_bot
  have hxv : X.C₀.f x = faltingsNoetherBasePoint v :=
    PrimeSpectrum.ext ((faltingsHodge_place_of_mem_closure p hpv x hx'.1).trans hp)
  obtain ⟨y, hy⟩ : x ∈ Set.range (X.C₀.f.fiberι (faltingsNoetherBasePoint v)) := by
    rw [Scheme.Hom.range_fiberι]; exact hxv
  refine ⟨y, ?_⟩
  exact ArithCoh.Deligne.Noether.meet_mem_fibreSingularSet X.C₀ X.dim v p c.1
    (fun h => hpc h) hp hc y
    (by show p.1 ⤳ X.C₀.f.fiberι (faltingsNoetherBasePoint v) y
        rw [hy]; exact specializes_iff_mem_closure.mpr hx'.1)
    (by show c.1.1 ⤳ X.C₀.f.fiberι (faltingsNoetherBasePoint v) y
        rw [hy]; exact specializes_iff_mem_closure.mpr hx'.2)

/-- **All but finitely many fibres are irreducible**, given finiteness of the singular places. -/
theorem faltingsHodgeAlmostAllIrreducible_of_singular_finite
    (hfin : {v : HeightOneSpectrum (𝓞 K) | (faltingsNoetherFibreSingularSet X.C₀ v).Nonempty}.Finite) :
    FaltingsHodgeAlmostAllIrreducible X := by
  refine ⟨hfin.toFinset, fun v hv p q hp hq => ?_⟩
  by_contra hpq
  exact hv (hfin.mem_toFinset.mpr (faltingsHodgeAI_singular_of_ne X v p q hp hq hpq))

end ArithCoh.Faltings.HodgeIndex
