import GateAFiniteThetaSourcePunctures
import Mathlib.Tactic.Group

/-! SOURCE-ONLY original cusp sheets, without choosing a primitive root or
identifying the graph deck group with a period quotient. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaCuspSheets
open TateCurvesTheta GateAFiniteThetaSourcePunctures
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- At each graph lattice label, EVERY original finite root-of-unity sheet is
retained. The root of unity is derived from u, not freely chosen. -/
theorem sourceCusp_iff_allSheets (T C : TateParameter K) (N : ℕ)
    (hroot : C.q^(2*N) = T.q) (u : Kˣ) :
    sourceCusp T N u ↔
      ∃ k : ℤ, ∃ ζ : Kˣ, ζ^(2*N)=1 ∧ u=ζ*C.q^k := by
  constructor
  · rintro ⟨k,hk⟩
    have hku : u^(2*N) = T.q^k := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] using hk
    refine ⟨k,u*(C.q^k)⁻¹,?_,?_⟩
    · rw [mul_pow, inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm k,
        zpow_mul, zpow_natCast, hroot, hku]
      simp
    · group
  · rintro ⟨k,ζ,hζ,rfl⟩
    refine ⟨k,?_⟩
    have he : (ζ*C.q^k)^(2*N)=T.q^k := by
      rw [mul_pow,hζ,one_mul,← zpow_natCast,← zpow_mul,mul_comm k,
        zpow_mul,zpow_natCast,hroot]
    exact congrArg (fun a : Kˣ => (a : K)) he

/-- On the corrected doubled source, the full removed cusp divisor consists
of BOTH sign sheets of the original period lattice for the u² Q-coordinate
projection. This is NOT the full native xG=[ell]Q puncture: its additional
ORIGINAL PsiSq_eff pullback remains required. No negative sheet is discarded. -/
theorem sourceCusp_one_iff_signLattice (T C : TateParameter K)
    (hroot : C.q^2 = T.q) (u : Kˣ) :
    sourceCusp T 1 u ↔ ∃ k : ℤ,
      (u : K) = ((C.q^k : Kˣ) : K) ∨
      (u : K) = -((C.q^k : Kˣ) : K) := by
  rw [sourceCusp_iff_allSheets T C 1 (by simpa using hroot) u]
  constructor
  · rintro ⟨k,ζ,hζ,rfl⟩
    have hs : (ζ : K)^2=1 := by
      simpa using congrArg (fun a : Kˣ => (a : K)) hζ
    refine ⟨k,?_⟩
    rcases (sq_eq_one_iff).mp hs with h | h
    · left; simp only [Units.val_mul,h,one_mul]
    · right; simp only [Units.val_mul,h,neg_one_mul]
  · rintro ⟨k,h | h⟩
    · refine ⟨k,1,by simp,?_⟩
      apply Units.ext
      simpa using h
    · refine ⟨k,-1,by simp,?_⟩
      apply Units.ext
      simpa using h

end Iut.SourceFaithful.GateAFiniteThetaCuspSheets
#print axioms Iut.SourceFaithful.GateAFiniteThetaCuspSheets.sourceCusp_iff_allSheets

#print axioms Iut.SourceFaithful.GateAFiniteThetaCuspSheets.sourceCusp_one_iff_signLattice
