module

public import RequestProject.Mumford.LocalCanonicalLatticeSpanCore

/-! Whole-lattice transport using the supplied generic map itself and its exact
normalization on actual integral sections. Verification status is recorded by
source-bound receipts. No generic-map comparison premise is introduced. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.OriginalS6Divisor
open ArithCoh.DRR

variable {R S F K M N : Type*}
  [CommRing R] [CommRing S] [Field F] [Field K]
  [Algebra R S] [Algebra S F] [Algebra R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]
  [Module S (K ⊗[R] M)]

/-- The actual integral equivalence and coefficient-one formula determine the
whole lattice image of the supplied generic map without unfolding that map. -/
theorem actualGenericMap_maps_localCanonicalLattice
    (e : (S ⊗[R] M) ≃ₗ[S] N)
    (g : (F ⊗[S] N) ≃ₗ[S] (K ⊗[R] M))
    (hg : ∀ m : M, g ((1 : F) ⊗ₜ[S] e ((1 : S) ⊗ₜ[R] m)) =
      (1 : K) ⊗ₜ[R] m) :
    (canLattice S F N).map g.toLinearMap =
      Submodule.span S (canLattice R K M : Set (K ⊗[R] M)) := by
  let u := (LinearEquiv.baseChange S F _ _ e).restrictScalars S
  have hu : (canLattice S F (S ⊗[R] M)).map u.toLinearMap =
      canLattice S F N := by
    have hmap : u.toLinearMap =
        (baseChangeEquiv (K := F) e).toLinearMap.restrictScalars S := rfl
    rw [hmap]
    exact canLattice_map_baseChangeEquiv (K := F) e
  calc
    (canLattice S F N).map g.toLinearMap =
        ((canLattice S F (S ⊗[R] M)).map u.toLinearMap).map g.toLinearMap :=
      congrArg (fun L => L.map g.toLinearMap) hu.symm
    _ = (canLattice S F (S ⊗[R] M)).map (u.trans g).toLinearMap := by
      rw [LinearEquiv.coe_trans, Submodule.map_comp]
    _ = Submodule.span S (canLattice R K M : Set (K ⊗[R] M)) :=
      genericTensorEquiv_maps_localCanonicalLattice (u.trans g) (by
        intro m
        simpa only [LinearEquiv.trans_apply, u, LinearEquiv.restrictScalars_apply,
          LinearEquiv.baseChange_tmul] using hg m)

end ArithCoh.Mumford.OriginalS6Divisor
