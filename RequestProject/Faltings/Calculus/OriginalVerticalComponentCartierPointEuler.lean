module

public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSheafEulerExact
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineResidue
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentH2Vanishing
public import RequestProject.DRR.Divisor.TwistTensor
public import RequestProject.DRR.Divisor.Insertion
public import RequestProject.SerreLambda.FibreCohomologyVanishing

/-!
# Finite-field Euler variation under an ACTUAL Cartier 0-cycle on C_v

This is the nontrivial geometric induction step toward finite-field
Riemann--Roch for the LITERAL original proper vertical component C_v.

Given an actual closed immersion a : Z ⟶ C_v such that
(1) Z is affine (for instance a finite closed 0-cycle), and
(2) its LITERAL immersion ideal sheaf is locally rank-one,
take any genuine locally rank-one L on the same original C_v.

The previous general finiteness theorem supplies all H^q of
L and L(-Z)=ker(L→a_*a^*L). It does not need L to extend from
the arithmetic surface. The actual short exact DRR insertion
sequence supplies the six-term cohomology sequence. The
EXISTING DRR exactness of the actual five maps plus the
preceding rank-nullity Euler theorem produces:

  χ(C_v,L) - χ(C_v,L(-Z)) =
    dim_{κ(v)} H⁰(Z,a^*L).

The H¹ of C_v is retained on both sides. ONLY the cohomology
H¹(Z,a^*L) vanishes, because the actual SUPPORT Z is affine and
the pulled-back line sheaf is quasicoherent. This is precisely
the distinction between a finite point insertion and the whole
proper vertical component.

The equation's RHS is the actual supported section dimension.
The additional geometric assertion that it equals deg(Z)
(independent of L), and generation of Pic(C_v) by such Cartier
0-cycles, remain separate, explicitly UNSOLVED RR steps.
No tautological definition of degree is introduced.

No fake nonzerodivisor equation or finite-flat horizontal
divisor is inserted. The actual Cartier property of a chosen
0-cycle is an explicit geometric hypothesis, not an assertion
that every point of the possibly singular C_v is Cartier.

Source candidate; no Lean/Lake/kernel verification.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.SerreLambda ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL original component's Euler dimension changes under an
honest Cartier 0-cycle insertion by the H⁰-dimension of its literal
supported quotient, without discarding H¹(C_v,−). -/
theorem originalVerticalComponent_cartierAffineInsertion_euler
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (hI : LocallyRankOne (immersionIdealSheaf a))
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let p := originalVerticalComponentToResidueField C x v hx
    originalVerticalComponent_anyLine_eulerDimension C x v hx L hL =
      originalVerticalComponent_anyLine_eulerDimension C x v hx
        (twistDown a L) (locallyRankOne_twistDown a L hI hL) +
      (Module.finrank k
        (HR (baseHom p) (restrictQuot a L) 0) : ℤ) := by
  let D := originalVerticalComponentScheme C x v hx
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  let φ := baseHom p
  let f := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app L
  let B := twistDown a L
  let Q := restrictQuot a L
  have hB : LocallyRankOne B :=
    locallyRankOne_twistDown a L hI hL
  letI : Epi f := closedImmersion_unit_epi a L hL
  have hS := abelianKernelSequence_shortExact f
  have hBfinite : ∀ q, Module.Finite k (HR φ B q) :=
    fun q => originalVerticalComponent_anyLine_Hq_finiteResidue
      C x v hx B hB q
  have hLfinite : ∀ q, Module.Finite k (HR φ L q) :=
    fun q => originalVerticalComponent_anyLine_Hq_finiteResidue
      C x v hx L hL q
  have hQfinite : ∀ q, Module.Finite k (HR φ Q q) :=
    finite_H_X₃_of_short_exact hS
      (baseAction φ B) (baseAction φ L) (baseAction φ Q)
      (fun r => module_baseAct_naturality φ (kernel.ι f) r)
      (fun r => module_baseAct_naturality φ f r)
      ⊤ hBfinite hLfinite
  letI : Module.Finite k (HR φ B 0) := hBfinite 0
  letI : Module.Finite k (HR φ B 1) := hBfinite 1
  letI : Module.Finite k (HR φ L 0) := hLfinite 0
  letI : Module.Finite k (HR φ L 1) := hLfinite 1
  letI : Module.Finite k (HR φ Q 0) := hQfinite 0
  letI : Module.Finite k (HR φ Q 1) := hQfinite 1
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ B) 0 ⊤) := hBfinite 0
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ B) 1 ⊤) := hBfinite 1
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ L) 0 ⊤) := hLfinite 0
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ L) 1 ⊤) := hLfinite 1
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ Q) 0 ⊤) := hQfinite 0
  letI : Module.Finite (IsLocalRing.ResidueField ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))) (RH (baseAction φ Q) 1 ⊤) := hQfinite 1
  have h2 : Subsingleton (HR φ B 2) :=
    originalVerticalComponent_residueFieldHR_Hq_subsingleton
      C x v hx B hB 2 (by omega)
  letI : CompactSpace Z := inferInstance
  have hRestr : LocallyRankOne ((Scheme.Modules.pullback a).obj L) :=
    pullback_locallyRankOne a L hL
  letI : ((Scheme.Modules.pullback a).obj L).IsQuasicoherent :=
    locallyRankOne_isQuasicoherent _ hRestr
  have hQ1 : Subsingleton (HR φ Q 1) :=
    restrictQuot_H_subsingleton a p L 1 (by omega)
  letI : Subsingleton (HR φ Q 1) := hQ1
  have hEuler := originalFiniteField_sheafEuler_exact
    hS
    (baseAction φ B) (baseAction φ L) (baseAction φ Q)
    (fun r => module_baseAct_naturality φ (kernel.ι f) r)
    (fun r => module_baseAct_naturality φ f r)
    h2
  have hEuler' :
      (Module.finrank k (HR φ L 0) : ℤ) -
        (Module.finrank k (HR φ L 1) : ℤ) =
      ((Module.finrank k (HR φ B 0) : ℤ) -
        (Module.finrank k (HR φ B 1) : ℤ)) +
      (Module.finrank k (HR φ Q 0) : ℤ) := by
    simpa only [Module.finrank_zero_of_subsingleton, Int.cast_zero, sub_zero] using hEuler
  exact hEuler'

end ArithCoh.Faltings.Calculus
