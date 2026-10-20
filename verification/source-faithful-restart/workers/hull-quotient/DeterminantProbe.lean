import Iut.Concrete.LocalConstruct.Hull
import Mathlib
open NumberField Module
open Iut.LocalConstruct
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K)
example : Module.IsTorsionFree ℤ_[p] (Tensor K (.finite p) c) := by infer_instance
example : Module.Free ℤ_[p] (integralClosure ℤ_[p] (Tensor K (.finite p) c)) := by
  haveI := finite_integralClosure p c
  infer_instance
#check Module.Basis.det_comp
#check Submodule.map_span
#check LinearMap.mul
#check Algebra.lmul
#check LinearMap.restrictScalars
#check FractionalIdeal
#check IsLocalization.IsInteger
#check Module.Basis.ofIsLocalizedModule
#check IsLocalizedModule.basis
#check IsLocalization.Away
