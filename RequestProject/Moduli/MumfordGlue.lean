module

public import RequestProject.Moduli.MumfordGlue_Triv
public import RequestProject.Moduli.MumfordGlue_Dictionary
public import RequestProject.Moduli.DetCohomology

/-!
# Gluing the global Mumford comparison: assembly

This is the assembly file for the global Mumford/Deligne comparison
(auditor item 3). It imports the two lemma files:
- `MumfordGlue_Triv`: the gluing machine (Picard triviality → global
  trivialization, canonical up to sign via rigidity);
- `MumfordGlue_Dictionary`: the lattice-to-system dictionary and the
  2-torsion-free global comparison.

and states the main theorems: canonicity of the glued comparison
(`global_mumford_canonical`) and its instantiation with the geometric Hodge
data (`global_mumford_geometric_hodge`).

## What is proved vs assumed

Proved: the gluing machine, the dictionary transfer, the 2-torsion-free
global comparison conditional on the dictionary and the odd datum,
canonicity up to sign.

Assumed (named, never `sorry`):
- `MumfordDictionary` — the geometric identification of the system class with
  the lattice Mumford difference (fibers of `Λ, D, Δ` + pullback compatibility).
- `OddMumfordDatum` (from `MumfordTwoTorsion`) — the odd-exponent datum killing
  the 2-torsion.
- `MumfordPoweredData` (M3) — the Mumford-1977 powered input, for the 2-primary
  side.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
open NumberField

universe u

namespace ArithCoh.Moduli.MumfordGlue

open ArithCoh.Mumford.MumfordTwoTorsion
open ArithCoh.Mumford.MumfordFiniteOrder
open ArithCoh.Mumford.IntegralLinesOmegaSq

/-! ## Main theorems -/

/-- **Canonicity of the glued comparison.** The 2-torsion-free global Mumford
    isomorphism is canonical up to sign: with units `±1`, every trivialization
    of the Mumford system agrees with the glued one up to sign. This is the
    strongest available global Mumford statement, discharging
    `MUM_glob_conditional`'s `τ_can` with the constructed trivialization. -/
theorem global_mumford_canonical (P : ModuliProblem.{u}) (M : MumfordData P)
    (K : Type*) [Field K] [NumberField K] (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R)
    (hunits : ∀ u : Rˣ, u = 1 ∨ u = -1)
    (τ : Trivialization P (mumfordSystem P M)) :
    (∀ x, (τ.triv F) x
      = ((globalMumfordTrivialization P M K I0 Pdl Dd dict h2 hodd).triv F) x) ∨
    (∀ x, (τ.triv F) x
      = -(((globalMumfordTrivialization P M K I0 Pdl Dd dict h2 hodd).triv F) x)) :=
  globalMumford_canonical_up_to_sign P M
    (global_mumford_comparison P M K I0 Pdl Dd dict h2 hodd) F hunits τ

/-! ## Instantiation with the geometric Hodge data -/

/-- The global comparison for the geometric Mumford data: Hodge bundle from
    `DetCohomology`, Deligne pairing and discriminant as line-bundle systems.
    (The Deligne-geom stream's `deligneOmegaOmega` is the lattice-level content
    for `deligne`; lifting it to a system is recorded in the dictionary.) -/
theorem global_mumford_geometric_hodge (P : ModuliProblem.{u})
    (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    (K : Type*) [Field K] [NumberField K] (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P (mumfordDataOfDetCohomology P inp deligne discriminant)
      K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R) :
    (mumfordSystem P (mumfordDataOfDetCohomology P inp deligne discriminant)).bundle F
      = 1 :=
  (global_mumford_comparison P _ K I0 Pdl Dd dict h2 hodd).trivClass F

end ArithCoh.Moduli.MumfordGlue
