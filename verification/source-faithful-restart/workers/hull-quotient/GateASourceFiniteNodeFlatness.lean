import GateASourceNodeFlatness
import GateASourceConstTower
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! SOURCE ONLY: finite original O_Kn, not infinite O_Jdouble. The first
lemma derives Dedekindness from the original fraction field and finite
separable extension; it supplies no PID/completion hypothesis. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateASourceFiniteNodeFlatness
open GateASourceConstants GateASourceConstTower

section Finite
variable (A K Ω : Type u) [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  [Algebra.IsAlgebraic K Ω] [CharZero K] (r : ℕ → Ω) (N : ℕ) [NeZero N]

/-- Dedekindness of the literal integral closure in the original finite
constant field; no local/PID assertion is added. -/
theorem finiteConstants_dedekind : IsDedekindDomain (Oring A K r N) :=
  integralClosure.isDedekindDomain A K (Kfield K r N)

/-- A prescribed root of a nonzero original parameter stays nonzero.
This uses the literal checked qElt power equation, with no new root choice. -/
theorem prescribedRoot_ne_zero (p : A) (m : ℕ) (hp : p ≠ 0) (hN : 0 < N) :
    qElt (Ω := Ω) K p m hN ≠ 0 := by
  intro hz
  have he := congrArg (fun x : Oring A K (rts p m Ω) N => val x)
    (qElt_pow (Ω := Ω) K p m hN)
  have hzero : val (0 : Oring A K (rts p m Ω) N) = 0 := rfl
  rw [hz, zero_pow hN.ne', hzero, val_algebraMap] at he
  have hA : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)
  apply pow_ne_zero m hp
  apply hA
  simpa only [map_zero] using he.symm

/-- Immediate annulus flatness at those SAME finite constants, conditional
only on the genuine geometric nonzero period, not on any flatness/Pic input. -/
theorem finiteConstants_annulusFlat (J : Ideal (Oring A K r N))
    (q : Oring A K r N) (hq : q ≠ 0) :
    Module.Flat (Oring A K r N) (annulusAlgebra (Oring A K r N) J q) := by
  letI := finiteConstants_dedekind A K Ω r N
  exact GateASourceNodeFlatness.actualAnnulus_flat _ J q hq
end Finite

open GateASourceConstTower.Actual ActualNativeTateBase ActualOriginalTateChain
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Nonzero original prescribed local period, derived from the genuine
Tate parameter and the original 2ell-th-power equation. -/
theorem originalParameter_ne_zero : parameter D w htwo hw ≠ 0 := by
  have ht : tateParameter D w hw ≠ 0 := by
    intro hz
    exact (D.tate.S w hw).t.q.ne_zero (congrArg Subtype.val hz)
  intro hz
  have he := parameter_pow D w htwo hw
  rw [hz, zero_pow (twoEll_pos D).ne'] at he
  exact ht he.symm

/-- SAME original all-level period q_n is nonzero; no period is replaced
by a uniformizer and no generic nonzero input is left for the source. -/
theorem originalLevelParameter_ne_zero (n : ℕ+) :
    (actualTower D w htwo hw).q n ≠ 0 := by
  change qElt (Ω := Ωw D w) (Kw D w) (parameter D w htwo hw) (2 * D.ℓ) n.pos ≠ 0
  exact prescribedRoot_ne_zero (Integers D w) (Kw D w) (Ωw D w)
    (n : ℕ) (parameter D w htwo hw) (2 * D.ℓ)
    (originalParameter_ne_zero D w htwo hw) n.pos

/-- Flatness of the actual finite coherent O_Kn node model. This is a
source theorem, with no supplied flatness, PID, completion or Pic premise. -/
theorem originalFiniteAnnulus_flat (n : ℕ+) :
    Module.Flat ((actualTower D w htwo hw).R n)
      (annulusAlgebra ((actualTower D w htwo hw).R n)
        ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)) := by
  letI : IsDedekindDomain ((actualTower D w htwo hw).R n) :=
    finiteConstants_dedekind (Integers D w) (Kw D w) (Ωw D w)
      (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w)) (n : ℕ)
  exact GateASourceNodeFlatness.actualAnnulus_flat _ _ _
    (originalLevelParameter_ne_zero D w htwo hw n)

end Iut.SourceFaithful.GateASourceFiniteNodeFlatness
#print axioms Iut.SourceFaithful.GateASourceFiniteNodeFlatness.finiteConstants_dedekind
#print axioms Iut.SourceFaithful.GateASourceFiniteNodeFlatness.finiteConstants_annulusFlat

#print axioms Iut.SourceFaithful.GateASourceFiniteNodeFlatness.originalLevelParameter_ne_zero

#print axioms Iut.SourceFaithful.GateASourceFiniteNodeFlatness.originalFiniteAnnulus_flat
