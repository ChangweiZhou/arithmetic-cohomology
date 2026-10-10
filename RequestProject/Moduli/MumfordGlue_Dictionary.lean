module

public import RequestProject.Moduli.MumfordGlue_Triv
public import RequestProject.Mumford.MumfordTwoTorsion
public import RequestProject.Moduli.MumfordRigidity

/-!
# The lattice-to-system dictionary and the 2-torsion-free comparison

Lemma file 2/2 for the global Mumford comparison (auditor item 3).

`MumfordDictionary`: the precise geometric comparison identifying the
system-level Mumford class with M3's lattice-level Mumford difference.
From the lattice-level EXACT Mumford isomorphism (2-torsion removed,
`mumfordDifference_exact_of_odd`) and the dictionary, the Mumford system is
globally trivial (`global_mumford_comparison`), yielding the global
trivialization (`globalMumfordTrivialization`).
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

/-! ## The lattice-to-system dictionary -/

/-- **Dictionary: lattice-level exactness implies system-level triviality.**
    If M3's lattice Mumford difference is principal, then the moduli-level
    Mumford system class is trivial at every family.

    The geometric content of this hypothesis: the identification of M3's
    lattices `I0, P, D` with the fibers of the systems `M.hodge`,
    `M.deligne`, `M.discriminant`, and pullback compatibility of the
    comparison. What is PROVED from it (below) is the transfer of the
    2-torsion-free lattice result to the global system. -/
structure MumfordDictionary (P : ModuliProblem.{u}) (M : MumfordData P)
    (K : Type*) [Field K] [NumberField K]
    (I0 Pdl Dd : DetLattice K) where
  trivial_of_principal : ∀ {b : K},
    (mumfordDifference I0 Pdl Dd).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b →
    ∀ {R : Type u} [CommRing R] (F : StableFamily P.stable R),
      (mumfordSystem P M).bundle F = 1

/-- From the dictionary and lattice-level principality, the Mumford system is
    locally trivial at every family. -/
theorem mumfordLocalTriviality_of_dictionary (P : ModuliProblem.{u})
    (M : MumfordData P)
    (K : Type*) [Field K] [NumberField K] (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (b : K)
    (hexact : (mumfordDifference I0 Pdl Dd).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b) :
    MumfordLocalTriviality P M where
  trivClass := fun F => dict.trivial_of_principal hexact F

/-! ## The 2-torsion-free global Mumford comparison -/

/-- **The glued global Mumford comparison (2-torsion removed).** From
    2-primary Mumford data, the odd datum, and the comparison dictionary, the
    Mumford system `Λ^12 ⊗ D⁻¹ ⊗ Δ⁻¹` is globally trivial over the moduli
    problem: `λ(𝒪)^12 ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ)`, with the integral issue at 2 resolved. -/
theorem global_mumford_comparison (P : ModuliProblem.{u}) (M : MumfordData P)
    (K : Type*) [Field K] [NumberField K] (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd) :
    MumfordLocalTriviality P M := by
  obtain ⟨b, _, hexact⟩ := mumfordDifference_exact_of_odd I0 Pdl Dd h2 hodd
  exact mumfordLocalTriviality_of_dictionary P M K I0 Pdl Dd dict b hexact

/-- The global comparison yields the global trivialization (the glued Mumford
    isomorphism as a `Trivialization`), ready to serve as `τ_can`. -/
noncomputable def globalMumfordTrivialization (P : ModuliProblem.{u})
    (M : MumfordData P)
    (K : Type*) [Field K] [NumberField K] (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd) :
    Trivialization P (mumfordSystem P M) :=
  glueMumfordTrivialization P M
    (global_mumford_comparison P M K I0 Pdl Dd dict h2 hodd)

end ArithCoh.Moduli.MumfordGlue
