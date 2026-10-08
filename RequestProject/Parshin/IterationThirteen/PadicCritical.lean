import RequestProject.Parshin.IterationThirteen.HenselCritical
import Mathlib.NumberTheory.Padics.Hensel

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen

/-- The Henselian structure used below is proved from mathlib's convergent
p-adic Newton iteration, rather than required as an additional assumption. -/
def provedPadicHenselian (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] where
  toIsLocalRing := inferInstance
  is_henselian f _ a he hd := by
    have hdn : ‖f.derivative.eval a‖=1 := PadicInt.isUnit_iff.mp hd
    have hen : ‖f.eval a‖<1 := PadicInt.not_isUnit_iff.mp (show ¬IsUnit (f.eval a) from he)
    have hineq : ‖f.aeval a‖<‖f.derivative.aeval a‖^2 := by
      simpa only [Polynomial.coe_aeval_eq_eval,hdn,one_pow] using hen
    obtain ⟨z,hz,hclose,_,_⟩ := hensels_lemma (p:=p) (F:=f) (a:=a) hineq
    refine ⟨z,?_,?_⟩
    · simpa only [Polynomial.coe_aeval_eq_eval,Polynomial.IsRoot] using hz
    · change ¬IsUnit (z-a)
      apply PadicInt.not_isUnit_iff.mpr
      simpa only [Polynomial.coe_aeval_eq_eval,hdn] using hclose

theorem padic_small_unit {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {n : ℕ} (hn : n.Prime) (hsmall : n≤5) : IsUnit (n:ℤ_[p]) := by
  apply PadicInt.isUnit_iff.mpr
  apply PadicInt.norm_natCast_eq_one_iff.mpr
  exact (Nat.coprime_primes Fact.out hn).mpr (by omega)

/-- For every rational prime p>=7 and every n>=1, this constructs an
actual p-adic critical point of the actual smoothing quartic. Its critical
value has precisely valuation n. No Henselian premise or valuation bound
is left for the caller to supply. Stable nodal chart identification remains
a separate geometric theorem. -/
theorem padic_critical_order {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (n : ℕ) (hn : 0<n) :
    ∃ q : ℤ_[p], criticalH q ((p:ℤ_[p])^n)=0 ∧
      q-1∈IsLocalRing.maximalIdeal ℤ_[p] ∧
      smoothingDx ((p:ℤ_[p])^n) q q 1=0 ∧
      smoothingDy ((p:ℤ_[p])^n) q q 1=0 ∧
      IsDiscreteValuationRing.addVal ℤ_[p]
        (smoothing ((p:ℤ_[p])^n) q q 1)=n := by
  letI : HenselianLocalRing ℤ_[p] := provedPadicHenselian p
  exact hensel_critical_uniformizer_order (p:ℤ_[p]) PadicInt.irreducible_p n hn
    (padic_small_unit hp (by norm_num : Nat.Prime 2) (by norm_num))
    (padic_small_unit hp (by norm_num : Nat.Prime 5) (by norm_num))

end ArithCoh.Parshin.IterationThirteen
