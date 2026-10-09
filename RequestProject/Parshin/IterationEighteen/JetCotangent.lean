import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen
abbrev JetAmbient := MvPolynomial (Fin 2) ℤ
variable (p : ℕ) [Fact p.Prime]

def jetEvaluation : JetAmbient →+* ZMod (p^2) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => 0)
def jetReduction : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ)≠0)) _
def residueEvaluation : JetAmbient →+* ZMod p := (jetReduction p).comp (jetEvaluation p)
def pointIdeal : Ideal JetAmbient := RingHom.ker (residueEvaluation p)
instance pointIdeal_maximal : (pointIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)

theorem jet_map_point_le :
    Ideal.map (jetEvaluation p) (pointIdeal p)≤
      Ideal.span ({(p:ZMod (p^2))}:Set (ZMod (p^2))) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro q hq
  change jetEvaluation p q∈Ideal.span {(p:ZMod (p^2))}
  change jetReduction p (jetEvaluation p q)=0 at hq
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (jetEvaluation p q)
  rw [← ha,map_intCast] at hq
  obtain ⟨b,hb⟩ := (CharP.intCast_eq_zero_iff (ZMod (p)) (p) a).mp hq
  apply Ideal.mem_span_singleton.mpr
  refine ⟨(b:ZMod (p^2)),?_⟩
  rw [← ha,hb,Int.cast_mul,Int.cast_natCast]

theorem jet_principal_square_zero :
    (Ideal.span ({(p:ZMod (p^2))}:Set (ZMod (p^2))))^2=⊥ := by
  rw [Ideal.span_singleton_pow]
  have hp : (p:ZMod (p^2))^2=0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero _ _
  simp [hp]

abbrev PointLocal := Localization.AtPrime (pointIdeal p)

theorem jet_unit_off_point {q : JetAmbient}
    (hq : q ∉ pointIdeal p) : IsUnit (jetEvaluation p q) := by
  letI : NeZero (p^2) := ⟨pow_ne_zero 2 (Fact.out (p := p.Prime)).ne_zero⟩
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (jetEvaluation p q)
  have hres : (n : ZMod (p)) ≠ 0 := by
    intro hz
    apply hq
    change jetReduction p (jetEvaluation p q) = 0
    rw [← hn, map_natCast]
    exact hz
  have hnd : ¬ p ∣ n := by
    intro hd
    exact hres ((CharP.cast_eq_zero_iff (ZMod (p)) (p) n).mpr hd)
  have hcop : n.Coprime (p) :=
    ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr hnd).symm
  rw [← hn, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) n (p)).mpr hcop

theorem point_square_jet_zero {q : JetAmbient}
    (hq : q ∈ (pointIdeal p)^2) : jetEvaluation p q = 0 := by
  have hle : Ideal.map (jetEvaluation p) ((pointIdeal p)^2) ≤
      (Ideal.span ({(p : ZMod (p^2))} :
        Set (ZMod (p^2))))^2 := by
    simp only [pow_two, Ideal.map_mul]
    exact Ideal.mul_mono (jet_map_point_le p) (jet_map_point_le p)
  rw [jet_principal_square_zero] at hle
  simpa using hle (Ideal.mem_map_of_mem (jetEvaluation p) hq)


/-- Uniform actual-local-ring cotangent certificate from a nonzero mod-p²
jet. The hypotheses test a polynomial; no geometric regularity is assumed. -/
theorem localized_jet_cotangent {f : JetAmbient}
    (hres : residueEvaluation p f=0) (hjet : jetEvaluation p f≠0) :
    algebraMap JetAmbient (PointLocal p) f∈IsLocalRing.maximalIdeal (PointLocal p) ∧
    algebraMap JetAmbient (PointLocal p) f∉(IsLocalRing.maximalIdeal (PointLocal p))^2 := by
  constructor
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hres
  · intro hf
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hf
    have hf' : algebraMap JetAmbient (PointLocal p) f∈
        Ideal.map (algebraMap JetAmbient (PointLocal p)) ((pointIdeal p)^2) := by
      simpa only [pow_two,Ideal.map_mul] using hf
    obtain ⟨s,hs,hsf⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (pointIdeal p).primeCompl (PointLocal p) ((pointIdeal p)^2) f).mp hf'
    have hu := jet_unit_off_point p (q := s) hs
    have hz := point_square_jet_zero p hsf
    rw [map_mul] at hz
    exact hjet (hu.mul_left_cancel (by simpa using hz))

end ArithCoh.Parshin.IterationEighteen
