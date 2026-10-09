import RequestProject.Parshin.IterationSixteen.CriticalCertificates
import RequestProject.Parshin.IterationSixteen.LocalCertificates

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen IterationFourteen IterationFifteen

theorem map_chartValue {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 14) (u v : R) :
    f (chartValue i u v)=chartValue i (f u) (f v) := by
  unfold chartValue
  split <;> simp [smoothing,node, map_ofNat, *]

theorem map_chartDx {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 14) (u v : R) :
    f (chartDx i u v)=chartDx i (f u) (f v) := by
  unfold chartDx
  split <;> simp [smoothingDx,nodeDx, map_ofNat, *]

theorem map_chartDy {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 14) (u v : R) :
    f (chartDy i u v)=chartDy i (f u) (f v) := by
  unfold chartDy
  split <;> simp [smoothingDy,nodeDy,nodeDz, map_ofNat, *]

theorem map_chartHessian {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 14) (u v : R) :
    f (chartHessian i u v)=chartHessian i (f u) (f v) := by
  unfold chartHessian
  split <;> simp [infinityHessian,smoothingHessianDet,smoothingHxx,smoothingHxy,smoothingHyy, map_ofNat, *]

/-- The point and Hessian certificates hold over every extension field of
the residue field; geometric nondegeneracy is not inferred from a sample. -/
theorem node_geometric_certificates (i : Fin 14) {K : Type*} [Field K]
    [CharP K (nodePrime i)] :
    chartValue i (nodeFirst i:K) (nodeSecond i:K)=0 ∧
    chartDx i (nodeFirst i:K) (nodeSecond i:K)=0 ∧
    chartDy i (nodeFirst i:K) (nodeSecond i:K)=0 ∧
    chartHessian i (nodeFirst i:K) (nodeSecond i:K)≠0 := by
  let f : ZMod (nodePrime i) →+* K := ZMod.castHom (dvd_refl (nodePrime i)) K
  obtain ⟨hv,hx,hy,hh,hn⟩ := node_modular_certificates i
  have hv' := congrArg f hv
  have hx' := congrArg f hx
  have hy' := congrArg f hy
  have hh' := congrArg f hh
  simp only [map_chartValue,map_chartDx,map_chartDy,map_chartHessian,
    map_intCast,map_natCast,map_zero] at hv' hx' hy' hh'
  refine ⟨hv',hx',hy',?_⟩
  rw [hh']
  intro h
  exact hn ((CharP.cast_eq_zero_iff (ZMod (nodePrime i)) (nodePrime i)
    (nodeHessianResidue i)).mpr
    ((CharP.cast_eq_zero_iff K (nodePrime i) (nodeHessianResidue i)).mp h))

theorem characteristic_two_fixed {K : Type*} [Field K] [CharP K 2]
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hf : smoothing 10031 x y z=0) (hx : smoothingDx 10031 x y z=0)
    (hy : smoothingDy 10031 x y z=0) (hz : nodeDz x y z=0) :
    (x=0 ∧ y=z ∧ z≠0) ∨ (y=0 ∧ x=z ∧ z≠0) := by
  have ht : (10031:K)=1 := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination 5015*h2
  rw [ht] at hf hx hy
  exact characteristic_two_critical_classification hnz hf hx hy hz

/-- All odd-characteristic critical vectors on Z=0 have the single
projective class [-1:1:0]. Its occurrence still requires t+2=0. -/
theorem infinity_critical_coordinates {K : Type*} [Field K] {t x y : K}
    (h2 : (2:K)≠0) (hnz : x≠0 ∨ y≠0)
    (hx : smoothingDx t x y 0=0) (hy : smoothingDy t x y 0=0)
    (hz : nodeDz x y 0=0) : y≠0 ∧ x= -y := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  have hxn : x≠0 := by
    intro h
    rw [h] at hy
    have he : (4:K)*y^3=0 := by simpa [smoothingDy,nodeDy] using hy
    have hy0 : y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4)
    exact hnz.elim (fun hn => hn h) (fun hn => hn hy0)
  have hyn : y≠0 := by
    intro h
    rw [h] at hx
    have he : (4:K)*x^3=0 := by simpa [smoothingDx,nodeDx] using hx
    exact hxn (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4))
  have he : x*y*(x+y)=0 := by
    unfold nodeDz at hz
    linear_combination -hz
  exact ⟨hyn,eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hxn hyn))⟩

theorem fixed_no_infinity {p : ℕ} {K : Type*} [Field K] [CharP K p]
    (h2 : ¬p∣2) (ht : ¬p∣10033) {x y : K} (hnz : x≠0 ∨ y≠0)
    (hx : smoothingDx 10031 x y 0=0) (hy : smoothingDy 10031 x y 0=0)
    (hz : nodeDz x y 0=0) : False := by
  have h2K : (2:K)≠0 := by
    change ¬((2:ℕ):K)=0
    rwa [CharP.cast_eq_zero_iff K p 2]
  have hc := infinity_parameter_zero h2K hnz hx hy hz
  have hc' : ((10033:ℕ):K)=0 := by norm_num at hc ⊢;exact hc
  exact ht ((CharP.cast_eq_zero_iff K p 10033).mp hc')

end ArithCoh.Parshin.IterationSixteen
