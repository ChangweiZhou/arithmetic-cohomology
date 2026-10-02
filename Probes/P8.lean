import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Basic

/-! P8: finite projective modules over `𝓞 K` have a single rank. -/

open NumberField

example (K : Type*) [Field K] [NumberField K] (P : Type*) [AddCommGroup P] [Module (𝓞 K) P]
    [Module.Finite (𝓞 K) P] [Module.Projective (𝓞 K) P] (p q : PrimeSpectrum (𝓞 K)) :
    Module.rankAtStalk (R := 𝓞 K) P p = Module.rankAtStalk (R := 𝓞 K) P q := by
  haveI : Module.FinitePresentation (𝓞 K) P := Module.finitePresentation_of_projective _ _
  haveI : Module.Flat (𝓞 K) P := inferInstance
  haveI : PreconnectedSpace (PrimeSpectrum (𝓞 K)) := inferInstance
  exact (Module.isLocallyConstant_rankAtStalk (R := 𝓞 K) (M := P)).apply_eq_of_preconnectedSpace p q
