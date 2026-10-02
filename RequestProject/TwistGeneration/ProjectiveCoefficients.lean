module

public import RequestProject.TwistGeneration.ProjectiveCoefficientNaturality
public import RequestProject.TwistGeneration.ProjectiveCoefficientTensor
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.Round4E.ProjectiveCurve

/-!
# Finite-projective coefficients on actual projective space

The base is the canonical structure morphism of the existing projective space.
The twisting sheaf is the existing `PNTwist`; the coefficient module need not be
free.  All degrees and twists are allowed, including `P ⊗_R O(-m)`.
-/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.Projective

namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)
  (P : Type) [AddCommGroup P] [Module R P]

/-- The actual `𝒪_{Pᴺ_R}`-module sheaf `P ⊗_R O(n)`. -/
abbrev PNTwistProjectiveCoefficient (n : ℤ) : (space R N).Modules :=
  projectiveCoefficient (baseHom (structureMap R N)) (PNTwist R N n) P

variable [Module.Finite R P] [Module.Projective R P]

/-- The coefficient sheaf is identified with the actual tensor sections on every open. -/
abbrev PNTwistProjectiveCoefficient_tensorSections (n : ℤ) (W : (space R N).Opens) :
    P ⊗[R] RSec (baseAction (baseHom (structureMap R N)) (PNTwist R N n)) W ≃ₗ[R]
      RSec (baseAction (baseHom (structureMap R N))
        (PNTwistProjectiveCoefficient R N P n)) W :=
  projectiveCoefficientTensorSections (baseHom (structureMap R N)) (PNTwist R N n) P W

/-- Identification with the ordinary tensor presheaf, including its actual restrictions. -/
abbrev PNTwistProjectiveCoefficient_tensorPresheafIso (n : ℤ) :
    projectiveTensorPresheaf (baseHom (structureMap R N)) (PNTwist R N n) P ≅
      (modAb (PNTwistProjectiveCoefficient R N P n)).val :=
  projectiveTensorPresheafIso (baseHom (structureMap R N)) (PNTwist R N n) P

/-- Sheafness of the ordinary tensor presheaf is proved from finite projectivity. -/
theorem PNTwistProjectiveCoefficient_tensor_isSheaf (n : ℤ) :
    (projectiveTensorPresheaf (baseHom (structureMap R N)) (PNTwist R N n) P).IsSheaf :=
  projectiveTensorPresheaf_isSheaf (baseHom (structureMap R N)) (PNTwist R N n) P

/-- The requested all-degree, base-linear finite-projective coefficient comparison. -/
abbrev PNTwistProjectiveCoefficient_cohomology (n : ℤ) (q : ℕ) :
    HR (baseHom (structureMap R N)) (PNTwistProjectiveCoefficient R N P n) q ≃ₗ[R]
      P ⊗[R] HR (baseHom (structureMap R N)) (PNTwist R N n) q :=
  projectiveCoefficientCohomology (baseHom (structureMap R N)) (PNTwist R N n) P q ⊤

/-- In particular this applies to the negative twists used in the actual resolution. -/
abbrev PNTwistProjectiveCoefficient_negative (m q : ℕ) :
    HR (baseHom (structureMap R N)) (PNTwistProjectiveCoefficient R N P (-(m : ℤ))) q ≃ₗ[R]
      P ⊗[R] HR (baseHom (structureMap R N)) (PNTwist R N (-(m : ℤ))) q :=
  PNTwistProjectiveCoefficient_cohomology R N P (-(m : ℤ)) q

/-- Naturality of the projective-space comparison in the finite projective module. -/
theorem PNTwistProjectiveCoefficient_naturality
    {Q : Type} [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (f : P →ₗ[R] Q) (n : ℤ) (q : ℕ)
    (x : HR (baseHom (structureMap R N)) (PNTwistProjectiveCoefficient R N P n) q) :
    PNTwistProjectiveCoefficient_cohomology R N Q n q
      (cohomologyLinearMap (baseHom (structureMap R N))
        (projectiveCoefficientMap (baseHom (structureMap R N)) (PNTwist R N n) f) q x) =
      f.rTensor (HR (baseHom (structureMap R N)) (PNTwist R N n) q)
        (PNTwistProjectiveCoefficient_cohomology R N P n q x) :=
  projectiveCoefficientCohomology_naturality (baseHom (structureMap R N))
    (PNTwist R N n) f q ⊤ x

end ArithCoh.TwistGeneration
