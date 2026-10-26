module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineFiniteness
public import RequestProject.Faltings.Calculus.OriginalVerticalCohomologyResidueScalar
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentResidueFactorization
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Actual finite-residue-field cohomology of ANY original component line

The earlier log-Euler source dealt only with the specific positive
surface twist i^*N(C_v). Finite-field curve RR must cover O_{C_v}
and general line sheaves too.

The previous geometric donor now derives finite O_K-cohomology for
EVERY locally rank-one L on the literal original C_v, by the
original C_v → P^d_{O_K} closed immersion. The preceding corrected
Γ(Spec κ(v)) isomorphism gives the SAME true base-scalar map
O_K → κ(v) → Γ(C_v).

Reusing originalCohomology_residueScalar_finite and Mathlib
Module.natCard_eq_pow_finrank gives genuine finite-dimensionality
and cardinality of the original component's actual Ext-based
H^q(C_v,L) in all degrees, including both 0 and 1. This does
not require a supplied Euler dimension, degree, Riemann--Roch,
smoothness or a finite-flat horizontal divisor.

The arithmetic genus is then DEFINED by 1−χ(O_Cv), valid even
if the integral curve is not geometrically connected or is
singular. It is not defined by a geometric smooth genus, and
no Riemann--Roch theorem is asserted by this definition.

Source candidates only. No Lean/kernel check claimed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Finite-dimensionality over the EXACT original finite residue
field κ(v), for EVERY genuine line sheaf of the original C_v. -/
theorem originalVerticalComponent_anyLine_Hq_finiteResidue
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    Module.Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v))
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) := by
  let rho := originalVerticalComponent_baseResidueRingHom v
  let psi := baseHom (originalVerticalComponentToResidueField C x v hx)
  have hfac := originalVerticalComponent_baseHom_factorsFiniteResidue C x v hx
  have hOK : Module.Finite (𝓞 K) (HR (psi.comp rho) L q) := by
    rw [← hfac]
    exact originalVerticalComponent_anyLine_Hq_finiteOK C x v hx L hL q
  exact originalCohomology_residueScalar_finite rho psi L q hOK

/-- Every H^q of EVERY actual original C_v line is a FINITE
set over κ(v), and its exact cardinal is a field-cardinality
power of the genuine dimension, in all degrees. -/
theorem originalVerticalComponent_anyLine_Hq_card_pow
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    Nat.card
        (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) =
      Nat.card k ^ Module.finrank k
        (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite k
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL q
  exact Module.natCard_eq_pow_finrank

/-- Actual finite-field Euler characteristic for ANY genuine
line sheaf on the ORIGINAL proper C_v; the potentially nonzero
H¹ term has its correct negative sign. -/
noncomputable def originalVerticalComponent_anyLine_eulerDimension
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) : ℤ := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  letI : Module.Finite k (HR (baseHom p) L 0) :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL 0
  letI : Module.Finite k (HR (baseHom p) L 1) :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL 1
  exact (Module.finrank k (HR (baseHom p) L 0) : ℤ) -
    (Module.finrank k (HR (baseHom p) L 1) : ℤ)

/-- The arithmetic genus of the LITERAL possibly singular original
vertical component is 1−χ(O_Cv), based on the genuinely finite H⁰
and H¹. It is NOT the geometric genus of its normalization.
In particular h⁰(O_Cv)=1 is NOT silently assumed: its actual constant
field may be larger than κ(v). -/
noncomputable def originalVerticalComponent_arithmeticGenus
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) : ℤ :=
  1 - originalVerticalComponent_anyLine_eulerDimension C x v hx
    (SheafOfModules.unit
      (originalVerticalComponentScheme C x v hx).ringCatSheaf)
    (fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : (originalVerticalComponentScheme C x v hx).Opens).ι⟩⟩)

/-- The structure-sheaf normalization is a genuine identity,
without ever assuming geometric connectedness, smoothness
or `h⁰(O_Cv)=1`. This is the RR BASE case, not the
general degree formula. -/
theorem originalVerticalComponent_structure_euler_eq_one_sub_genus
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    originalVerticalComponent_anyLine_eulerDimension C x v hx
      (SheafOfModules.unit
        (originalVerticalComponentScheme C x v hx).ringCatSheaf)
      (fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : (originalVerticalComponentScheme C x v hx).Opens).ι⟩⟩) =
      1 - originalVerticalComponent_arithmeticGenus C x v hx := by
  unfold originalVerticalComponent_arithmeticGenus
  ring

end ArithCoh.Faltings.Calculus
