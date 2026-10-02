import Mathlib.Algebra.Module.DedekindDomain
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Length

/-! P1: finite length of finitely generated torsion modules over a Dedekind domain. -/

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsion R M]

-- P1a: is there an instance?
example : IsArtinian R M := inferInstance

#check @Submodule.exists_isInternal_prime_power_torsion
#check @Module.length_ne_top
#check @Module.length_ne_top_iff
#check @IsFiniteLength
