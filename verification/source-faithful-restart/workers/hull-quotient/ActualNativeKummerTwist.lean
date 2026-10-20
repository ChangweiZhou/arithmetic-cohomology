import SourceThetaDataCarrier
import ActualThetaSectionExtension
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Genuine native Kummer twists of the actual theta extension

EtTh Definition2.13(i): the K^times part of D_Y acts by Kummer twists
on PiY[mu_N]. These generators use actual roots of actual native K units
in the original PadicAlgCl, with the real Krull Galois action. Root
stabilizers prove continuity; it is not an anonymous cocycle hypothesis.

This file does not yet construct the whole D_Y/outer-automorphism subgroup,
the source theta section, normalized IUTII mu-minus evaluation or Ind3.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualNativeKummerTwist
open NumberField Iut.Anabelian
open scoped Pointwise
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaSectionExtension
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The actual field-valued Galois orbit of a root is locally constant in the native Krull topology. -/
theorem rootOrbit_locallyConstant (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ) :
    IsLocallyConstant (fun σ : GK h27 D w => galoisAction h27 D w σ (r : PadicAlgCl _)) := by
  let K := ActualNonarchPrimeStrip.localField D w
  let O := PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
  letI : Algebra.IsIntegral K O := ⟨fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℚ_[ActualNonarchPrimeStrip.prime D w]) x).tower_top⟩
  change IsLocallyConstant (fun σ : O ≃ₐ[K] O => σ (r : O))
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  let H := MulAction.stabilizer (O ≃ₐ[K] O) (r : O)
  refine ⟨σ • (H : Set (O ≃ₐ[K] O)),
    (stabilizer_isOpen_of_isIntegral (r : O)).leftCoset σ,
    ⟨1,H.one_mem,mul_one σ⟩,?_⟩
  rintro τ ⟨t,ht,rfl⟩
  change σ (t (r : O)) = σ (r : O)
  exact congrArg σ ht

/-- Native K is included in its original algebraic closure by the ACTUAL subtype embedding. -/
def nativeUnit (a : (ActualNonarchPrimeStrip.localField D w)ˣ) :
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ :=
  Units.map (ActualNonarchPrimeStrip.localField D w).subtype.toMonoidHom a

/-- Every native Galois automorphism fixes each native unit BEFORE extracting roots/quotienting. -/
theorem nativeUnit_fixed (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (σ : GK h27 D w) :
    Units.map (galoisAction h27 D w σ).toMonoidHom (nativeUnit h27 D w a) =
      nativeUnit h27 D w a := by
  apply Units.ext
  exact (galoisAction h27 D w σ).commutes a.1

/-- The genuine Kummer value sigma(r)/r in the ACTUAL mu_N, for a true N-th root of a native unit. -/
def kummerValue (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) (σ : GK h27 D w) : Mu h27 D w m :=
  ⟨Units.map (galoisAction h27 D w σ).toMonoidHom r / r,by
    rw [mem_rootsOfUnity,div_pow,← map_pow,hr,nativeUnit_fixed,div_self']⟩

/-- Genuine root-stabilizer openness proves continuity of the actual Kummer values. -/
theorem kummerValue_continuous (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) : Continuous (kummerValue h27 D w m a r hr) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [(rootOrbit_locallyConstant h27 D w r).eventually_eq σ] with τ hτ
  apply Subtype.ext
  apply Units.ext
  simpa [kummerValue] using hτ

/-- The actual native Kummer cocycle pulled back along the SAME original arithmetic projection. -/
def kummerCocycle (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) : ContinuousMuCocycle h27 D w A C m where
  value g := kummerValue h27 D w m a r hr (arithmetic h27 D w A g.1)
  continuous_value := (kummerValue_continuous h27 D w m a r hr).comp
    ((arithmetic_continuous h27 D w A).comp continuous_subtype_val)
  cocycle g h := by
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul,map_mul]
    simp only [kummerValue,galoisMu,MonoidHom.coe_mk,OneHom.coe_mk,Subtype.coe_mk,
      Units.val_mul,Units.val_div_eq_div_val,Units.coe_map]
    change galoisAction h27 D w (arithmetic h27 D w A g.1)
        (galoisAction h27 D w (arithmetic h27 D w A h.1) (r : PadicAlgCl _)) / r =
      galoisAction h27 D w (arithmetic h27 D w A g.1)
        (galoisAction h27 D w (arithmetic h27 D w A h.1) (r : PadicAlgCl _) / r) *
      (galoisAction h27 D w (arithmetic h27 D w A g.1) (r : PadicAlgCl _) / r)
    rw [map_div₀]
    have hnr : galoisAction h27 D w (arithmetic h27 D w A g.1) (r : PadicAlgCl _) ≠ 0 :=
      (map_ne_zero (galoisAction h27 D w (arithmetic h27 D w A g.1))).mpr r.ne_zero
    field_simp [r.ne_zero,hnr]

/-- True Kummer twisting on the ACTUAL extension fixes its original graph-kernel quotient. -/
def cocycleTwist (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) : MulAut (PiYMu h27 D w A C m) where
  toFun z := ⟨c.value z.right * z.left,z.right⟩
  invFun z := ⟨z.left / c.value z.right,z.right⟩
  left_inv z := by apply SemidirectProduct.ext <;> simp
  right_inv z := by apply SemidirectProduct.ext <;> simp
  map_mul' z t := by
    apply SemidirectProduct.ext
    · change c.value (z.right*t.right) *
        (z.left * graphMuAction h27 D w A C m z.right t.left) =
      (c.value z.right*z.left) * graphMuAction h27 D w A C m z.right
        (c.value t.right*t.left)
      rw [c.cocycle,map_mul]
      have hphi (g : PiY h27 D w C) (a : Mu h27 D w m) :
          graphMuAction h27 D w A C m g a =
            galoisMu h27 D w m (arithmetic h27 D w A g.1) a := rfl
      simp_rw [hphi]
      ac_rfl
    · rfl

/-- Actual Kummer twists preserve the source quotient literally. -/
theorem cocycleTwist_projects (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m)
    (z : PiYMu h27 D w A C m) :
    extensionProjection h27 D w A C m (cocycleTwist h27 D w A C m c z) =
      extensionProjection h27 D w A C m z := rfl

/-- The K^times generator is a true native Kummer twist, not a freely supplied automorphism. -/
def nativeKummerTwist (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) : MulAut (PiYMu h27 D w A C m) :=
  cocycleTwist h27 D w A C m (kummerCocycle h27 D w A C m a r hr)

/-- The actual coefficient coordinate is continuous in the native extension topology. -/
theorem extension_left_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) :
    Continuous (fun z : PiYMu h27 D w A C m => z.left) := by
  have h : Continuous (SemidirectProduct.equivProd : PiYMu h27 D w A C m →
      Mu h27 D w m × PiY h27 D w C) := continuous_induced_dom
  exact continuous_fst.comp h

/-- The SAME original graph coordinate is continuous, without changing its topology. -/
theorem extension_right_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) :
    Continuous (fun z : PiYMu h27 D w A C m => z.right) := by
  have h : Continuous (SemidirectProduct.equivProd : PiYMu h27 D w A C m →
      Mu h27 D w m × PiY h27 D w C) := continuous_induced_dom
  exact continuous_snd.comp h

/-- Actual Kummer twisting is continuous on the genuine arithmetic extension. -/
theorem cocycleTwist_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) :
    Continuous (cocycleTwist h27 D w A C m c) :=
  continuous_induced_rng.mpr
    (((c.continuous_value.comp (extension_right_continuous h27 D w A C m)).mul
      (extension_left_continuous h27 D w A C m)).prodMk
      (extension_right_continuous h27 D w A C m))

/-- The actual inverse twist is continuous too, as required by the source topological automorphism group. -/
theorem cocycleTwist_symm_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) :
    Continuous (cocycleTwist h27 D w A C m c).symm :=
  continuous_induced_rng.mpr
    (((extension_left_continuous h27 D w A C m).div'
      (c.continuous_value.comp (extension_right_continuous h27 D w A C m))).prodMk
      (extension_right_continuous h27 D w A C m))

/-- The true topological Kummer-twist automorphism, retaining actual field roots and arithmetic action. -/
def nativeKummerContinuousTwist (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) :
    PiYMu h27 D w A C m ≃ₜ* PiYMu h27 D w A C m :=
  { nativeKummerTwist h27 D w A C m a r hr with
    continuous_toFun := cocycleTwist_continuous h27 D w A C m
      (kummerCocycle h27 D w A C m a r hr)
    continuous_invFun := cocycleTwist_symm_continuous h27 D w A C m
      (kummerCocycle h27 D w A C m a r hr) }

/-- The ratio of ANY two actual N-th roots is a genuine coefficient root of unity. -/
def rootRatio (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r s : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) (hs : s^m = nativeUnit h27 D w a) : Mu h27 D w m :=
  ⟨s/r,by rw [mem_rootsOfUnity,div_pow,hr,hs,div_self']⟩

/-- ALL actual root choices give the SAME native Kummer H1 class via true coefficient coboundaries.
No root orbit is discarded or identified before establishing the actual change of trivialization. -/
theorem rootChoice_coboundary (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (a : (ActualNonarchPrimeStrip.localField D w)ˣ)
    (r s : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ)
    (hr : r^m = nativeUnit h27 D w a) (hs : s^m = nativeUnit h27 D w a) :
    CoboundaryEquivalent h27 D w A C m (kummerCocycle h27 D w A C m a r hr)
      (kummerCocycle h27 D w A C m a s hs) := by
  refine ⟨rootRatio h27 D w m a r s hr hs,fun g => ?_⟩
  apply Subtype.ext
  simp only [kummerCocycle,kummerValue,rootRatio,galoisMu,
    MonoidHom.coe_mk,OneHom.coe_mk,Subtype.coe_mk]
  let f : (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ →*
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ :=
    Units.map (galoisAction h27 D w (arithmetic h27 D w A g.1)).toMonoidHom
  change f s/s = (f (s/r)/(s/r)) * (f r/r)
  rw [map_div]
  generalize f r = R
  generalize f s = S
  symm
  rw [div_mul_eq_mul_div,div_mul_div_cancel,div_div_div_cancel_right]

end Iut.SourceFaithful.ActualNativeKummerTwist

-- Declaration-local audit.
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.rootOrbit_locallyConstant
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.nativeUnit
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.nativeUnit_fixed
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.kummerValue
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.kummerValue_continuous
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.kummerCocycle
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.cocycleTwist
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.cocycleTwist_projects
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.nativeKummerTwist
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.extension_left_continuous
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.extension_right_continuous
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.cocycleTwist_continuous
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.cocycleTwist_symm_continuous
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.nativeKummerContinuousTwist
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.rootRatio
#print axioms Iut.SourceFaithful.ActualNativeKummerTwist.rootChoice_coboundary
