import ActualMonoanalyticIsometries
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Actual semilinear native unit-log action needed by full Ind1

AbsTopIII Proposition5.8(i),(ii); IUT III Proposition1.2(vi); II Example1.8(iv).
Unlike Ind2, a source category isomorphism can change the entire local
Galois group through a topological automorphism. The native additive map
must intertwine that automorphism and transport EVERY fixed-PREQUOTIENT
unit image H -> sigma(H). All objects below are actual PadicAlgCl and its
actual unit-perfection/logarithm, not copied lattice interfaces.

The arithmetic/category reconstruction existence is an explicitly named
upstream input in a separate integration; this file proves the resulting
actual unit transport, actual ground-field restriction and native shell law.
No Theta-bound or final compatibility is an input.
-/
noncomputable section
namespace Iut.SourceFaithful.ActualSemilinearNativeLogAction

open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualMonoanalyticIsometries

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Literal actual native-log transport over a FULL topological Galois isomorphism. -/
structure Map (σ : GK p K ≃ₜ* GK p K) where
  linear : PadicAlgCl p ≃ₗ[ℚ_[p]] PadicAlgCl p
  galois : ∀ (g : GK p K) x, linear (g x) = σ g (linear x)
  lattice : ∀ (H : Subgroup (GK p K)), IsOpen (H : Set (GK p K)) → ∀ x,
    linear x ∈ logUnitLattice p L K (H.map σ.toMulEquiv.toMonoidHom) ↔
      x ∈ logUnitLattice p L K H

variable {p L K} {σ : GK p K ≃ₜ* GK p K}

/-- The inverse map intertwines the inverse FULL Galois-group automorphism. -/
theorem inverse_galois (e : Map p L K σ) (g : GK p K) (x : PadicAlgCl p) :
    e.linear.symm (g x) = σ.symm g (e.linear.symm x) := by
  apply e.linear.injective
  rw [e.linear.apply_symm_apply, e.galois, σ.apply_symm_apply, e.linear.apply_symm_apply]

/-- Galois transport retains the actual ground local field, without preserving multiplication. -/
theorem map_mem_ground (e : Map p L K σ) {x : PadicAlgCl p} (hx : x ∈ K) :
    e.linear x ∈ K := by
  have hfixed : ∀ g : GK p K, g (e.linear x) = e.linear x := by
    intro g
    obtain ⟨h, rfl⟩ := σ.surjective g
    rw [← e.galois]
    exact congrArg e.linear (h.commutes ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (e.linear x)).mpr hfixed
  exact hy ▸ y.property

/-- The actual inverse map retains that SAME ground local field. -/
theorem inverse_mem_ground (e : Map p L K σ) {x : PadicAlgCl p} (hx : x ∈ K) :
    e.linear.symm x ∈ K := by
  have hfixed : ∀ g : GK p K, g (e.linear.symm x) = e.linear.symm x := by
    intro g
    have h := inverse_galois e (σ g) x
    rw [σ.symm_apply_apply] at h
    rw [← h]
    exact congrArg e.linear.symm ((σ g).commutes ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (e.linear.symm x)).mpr hfixed
  exact hy ▸ y.property

/-- The action on the ORIGINAL selected ground field, derived from its true embedding. -/
def groundEquiv (e : Map p L K σ) : K ≃ₗ[ℚ_[p]] K where
  toFun x := ⟨e.linear x, map_mem_ground e x.property⟩
  invFun x := ⟨e.linear.symm x, inverse_mem_ground e x.property⟩
  left_inv x := Subtype.ext (e.linear.symm_apply_apply x)
  right_inv x := Subtype.ext (e.linear.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.linear.map_add x y)
  map_smul' r x := Subtype.ext (e.linear.map_smul r x)

@[simp] theorem groundEquiv_val (e : Map p L K σ) (x : K) :
    ((groundEquiv e x : K) : PadicAlgCl p) = e.linear (x : PadicAlgCl p) := rfl

/-- The SAME transport on the ORIGINAL quotient-unit perfection carrier. -/
def unitTransport (e : Map p L K σ) : Additive (UnitsModTorsion p) ≃+ Additive (UnitsModTorsion p) :=
  L.log.trans (e.linear.toAddEquiv.trans L.log.symm)

@[simp] theorem unitTransport_log (e : Map p L K σ) (x : Additive (UnitsModTorsion p)) :
    L.log (unitTransport e x) = e.linear (L.log x) := by
  exact L.log.apply_symm_apply _

/-- It transports the IMAGE of fixed PREQUOTIENT units, with the original full H marking. -/
theorem unitTransport_lattice (e : Map p L K σ) (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) (x : UnitsModTorsion p) :
    (unitTransport e (Additive.ofMul x)).toMul ∈ invariantLattice K
      (H.map σ.toMulEquiv.toMonoidHom) ↔ x ∈ invariantLattice K H := by
  rw [← mem_logUnitLattice p L K _ ((unitTransport e (Additive.ofMul x)).toMul)]
  change L.log (unitTransport e (Additive.ofMul x)) ∈ _ ↔ _
  rw [unitTransport_log, e.lattice H hH, mem_logUnitLattice]

/-- Thus the native top-stage shell is preserved by the FULL Ind1 transport. -/
theorem top_lattice (e : Map p L K σ) (x : PadicAlgCl p) :
    e.linear x ∈ logUnitLattice p L K ⊤ ↔ x ∈ logUnitLattice p L K ⊤ := by
  have htop : (⊤ : Subgroup (GK p K)).map σ.toMulEquiv.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective σ.toMulEquiv.toMonoidHom σ.surjective
  simpa only [htop] using e.lattice ⊤ isOpen_univ x

end Iut.SourceFaithful.ActualSemilinearNativeLogAction

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.Map
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.inverse_galois
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.map_mem_ground
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.inverse_mem_ground
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.groundEquiv
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.groundEquiv_val
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.unitTransport
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.unitTransport_log
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.unitTransport_lattice
#print axioms Iut.SourceFaithful.ActualSemilinearNativeLogAction.top_lattice
