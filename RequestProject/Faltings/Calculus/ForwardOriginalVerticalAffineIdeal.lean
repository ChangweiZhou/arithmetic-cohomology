import RequestProject.Faltings.Calculus.ForwardOriginalBaseResidueKernel
import RequestProject.Faltings.Calculus.ForwardOriginalFibreGlobalTensorMap
import RequestProject.Faltings.Calculus.ForwardActualVerticalIdealAffine
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Faltings 1984 §2: actual horizontal divisor's pulled-back vertical ideal = v Γ(E)

Earlier:
* the original W_v fibre has been identified with
    Spec(B ⊗[O_K] κ(v)), B := Γ(E.D,⊤);
* the TRUE global restriction Γ(E)→Γ(W_v) has been proved
  conjugate to the tensor inclusion B→B⊗κ(v);
* the original finite-prime residue evaluation has kernel
  v.asIdeal and is surjective;
* Mathlib's quotient/tensor algebra isomorphism computes the kernel
  for B→B⊗(O_K/v);
* Mathlib's `TensorProduct.congr` transports algebra
  isomorphisms of the residue-field factor.

Here we compose these SOURCE GEOMETRIC results to prove:

  ker( Γ(E.D,⊤) → Γ(W_v,⊤) ) = v · Γ(E.D,⊤),

and, by the prior actual Cartier ideal-sheaf base-change theorem,

  (ker(X_v→X).comap E.ι).ideal(⊤) = v · Γ(E.D,⊤).

There is NO arbitrary auxiliary affine B, no assumed numeric
intersection value, no hCard, no artificial sheaf isomorphism
and no assumption of the final H×V stalk kernel equality.

This closes the GLOBAL AFFINE vertical ideal comparison for
the existing DRR effective relative Cartier divisor.
The remaining LOCAL step is localization of this original
global sheaf ideal and identification with the image of the
true vertical ideal in O_X,x via the original Cartesian square.
The pinned `IsLocalization.ker_map` and `Spec.stalkIso`
are already in the forward graph.

Source-level WIP until the pinned compiler and kernel checks pass.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The quotient residue-ring equivalence at the true finite
prime is an ALGEBRA equivalence over O_K, not merely a
ring equivalence: it respects the actual original base
evaluation homomorphism O_K→κ(v). -/
noncomputable def originalFinitePrime_schemeResidueAlgEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    (𝓞 K ⧸ v.asIdeal) ≃ₐ[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v) := by
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let e := (originalFinitePrime_schemeResidueEquiv v).symm
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro a
  have he := congrArg
    (fun f : 𝓞 K →+*
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v) => f a)
    (originalFinitePrime_baseResidueRingHom_eq v)
  change
    ((Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
      (originalFiniteBasePrime v)).inv.hom)
        (algebraMap (𝓞 K) v.asIdeal.ResidueField a) =
      originalBaseSchemeResidueRingHom (originalFiniteBasePrime v) a
  exact he.symm

/-- The ACTUAL vertical finite-place tensor fibre is obtained
from the ideal quotient tensor fibre by an ORIGINAL O_K-algebra
equivalence on the second factor. No ungrounded hTensorIso. -/
noncomputable def originalHorizontal_verticalResidueTensorEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    (Γ(E.D, ⊤) ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) ≃ₐ[𝓞 K]
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  exact Algebra.TensorProduct.congr
    (AlgEquiv.refl : Γ(E.D, ⊤) ≃ₐ[𝓞 K] Γ(E.D, ⊤))
    (originalFinitePrime_schemeResidueAlgEquiv v)

/-- The tensor equivalence preserves the ORIGINAL inclusion
B→B⊗κ(v), where B=Γ(E.D). This compatibility is derived
from the pinned tensor-map formula, not passed as hFibre. -/
theorem originalHorizontal_verticalResidueTensorEquiv_inclusion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := Γ(E.D, ⊤))
      (B := (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))) =
      (originalHorizontal_verticalResidueTensorEquiv C E v).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom
          (R := 𝓞 K) (A := Γ(E.D, ⊤))
          (B := 𝓞 K ⧸ v.asIdeal)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  ext b
  change (b ⊗ₜ[𝓞 K] (1 : (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))) =
    (originalHorizontal_verticalResidueTensorEquiv C E v)
      (b ⊗ₜ[𝓞 K] (1 : (𝓞 K ⧸ v.asIdeal)))
  simp only [originalHorizontal_verticalResidueTensorEquiv,
    Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_apply,
    map_one]

/-- The source-specific affine tensor-kernel equality using the
TRUE scheme residue field κ(v), not just a surrogate O_K/v.
No artificial hCard or assumed compatibility of ring maps. -/
theorem originalHorizontal_verticalSchemeTensor_ker
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    RingHom.ker
      (Algebra.TensorProduct.includeLeftRingHom
        (R := 𝓞 K) (A := Γ(E.D, ⊤))
        (B := (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))) =
      v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  rw [originalHorizontal_verticalResidueTensorEquiv_inclusion C E v,
      RingHom.ker_comp_of_injective
        _ (originalHorizontal_verticalResidueTensorEquiv C E v).injective]
  exact originalHorizontal_globalVerticalTensor_ker C E v

/-- TRUE global arithmetic vertical Cartier-ideal kernel:
the restriction of global functions on the ORIGINAL effective
relative Cartier divisor E to its original special fibre W_v
has kernel exactly v·Γ(E). No abstract H×V intersection
coefficient is used anywhere in the proof. -/
theorem originalHorizontal_verticalGlobalRestrictionKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    RingHom.ker
      (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop).hom =
      v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E) := by
  rw [originalHorizontal_fibreGlobalKernel_eq_tensorKernel C E
    (originalFiniteBasePrime v)]
  exact originalHorizontal_verticalSchemeTensor_ker C E v

/-- The ACTUAL GLOBAL pulled-back vertical Cartier ideal sheaf on
the affine E.D has ideal `v·Γ(E.D)` over the whole E.D.
This combines the previously derived scheme-theoretic
base-change of the ORIGINAL vertical divisor and the
source-specific tensor kernel, never the final local
intersection number or RR. -/
theorem originalHorizontal_verticalCartierIdeal_top_eq_basePrime
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal
      ⟨⊤, isAffineOpen_top E.D⟩ =
      v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E) := by
  rw [originalHorizontalVertical_actualFibreIdeal_top C E v]
  exact originalHorizontal_verticalGlobalRestrictionKernel C E v

end ArithCoh.Faltings.Calculus
