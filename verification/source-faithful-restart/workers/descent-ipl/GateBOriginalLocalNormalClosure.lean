import GateBOriginalLocalNormalization

/-! Derive normality of the SAME original function closure over the SAME
auxiliary normalization parameter. It is NOT assumed algebraic over the global
constant field: only over the actual completed one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalLocalNormalClosure
open AffOrbicurve IntermediateField Iut.Anabelian GateBOriginalLocalValues

private theorem coordinate_exists {k : Type u} [Field k] [CharZero k]
    (X : Orbicurve k) : ∃ a, realizeValue X a = Genuine.xG X.E := by
  classical
  cases X with | @mk E hE l M pm =>
  cases pm
  · exact ⟨⟨⟨Genuine.xG E, (Genuine.geomField E l M).algebraMap_mem
      ⟨Genuine.xG E, Genuine.xG_mem_xLine E⟩⟩, Genuine.xG_mem_coordRing E⟩, rfl⟩
  · exact ⟨⟨⟨Genuine.xG E, (Genuine.coarseField E l M true).algebraMap_mem
      ⟨Genuine.xG E, Genuine.xG_mem_xLine E⟩⟩, Genuine.xG_mem_coordRing E⟩, rfl⟩

/-- Every marked normalization of the literal original coordinate ring contains
its original x-coordinate, hence the whole original closure is algebraic and
normal over its auxiliary parameter field. -/
theorem normal_of_marked_source
    {k : Type u} [Field k] [CharZero k] (X : Orbicurve k)
    (z : Genuine.Ω X.E) (L : IntermediateField (K₀ k z) (Genuine.Ω X.E))
    [FiniteDimensional (K₀ k z) L]
    (ψ : (Genuine.realize X.E X.level X.M X.pm).A ≃ₐ[k] coordRing k z L)
    (hψ : ∀ a, ((ψ a : L) : Genuine.Ω X.E) = realizeValue X a) :
    Normal (K₀ k z) (Genuine.Ω X.E) := by
  classical
  obtain ⟨a, ha⟩ := coordinate_exists X
  have hx : Genuine.xG X.E ∈ L := by
    rw [← ha, ← hψ a]
    exact (ψ a).val.property
  have h : Genuine.xLine X.E ≤ L.restrictScalars k :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  letI : Algebra (Genuine.xLine X.E) L := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower (Genuine.xLine X.E) L (Genuine.Ω X.E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic L (Genuine.Ω X.E) :=
    Algebra.IsAlgebraic.tower_top (K := Genuine.xLine X.E) L
  haveI : Algebra.IsAlgebraic (K₀ k z) (Genuine.Ω X.E) :=
    Algebra.IsAlgebraic.trans (K₀ k z) L (Genuine.Ω X.E)
  letI : IsAlgClosure (K₀ k z) (Genuine.Ω X.E) := ⟨inferInstance, inferInstance⟩
  infer_instance

end Iut.SourceFaithful.GateBOriginalLocalNormalClosure
#print axioms Iut.SourceFaithful.GateBOriginalLocalNormalClosure.normal_of_marked_source
