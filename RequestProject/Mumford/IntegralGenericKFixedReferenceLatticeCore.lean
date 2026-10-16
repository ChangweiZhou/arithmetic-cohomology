module

public import RequestProject.Mumford.IntegralGenericKBaseChangeCore
public import RequestProject.Mumford.LocalCanonicalLatticeActualMapCore
public import RequestProject.Mumford.DeterminantIdealScalarSpanCore
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-! The direct K-generic map on the whole canonical lattice and on its fixed
reference determinant ideal. The reference basis is pulled back along the same
map, preserving its original index. No determinant comparison scalar is chosen.
Verification status is recorded separately. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.OriginalS6Divisor
open ArithCoh.DRR

variable {R S K M N : Type*}
  [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- The same direct K map sends the actual integral lattice onto the native
scalar span of the original canonical lattice. -/
theorem integralGenericKEquiv_canLattice
    (e : (S ⊗[R] M) ≃ₗ[S] N) :
    (canLattice S K N).map ((integralGenericKEquiv e).restrictScalars S).toLinearMap =
      Submodule.span S (canLattice R K M : Set (K ⊗[R] M)) :=
  actualGenericMap_maps_localCanonicalLattice
    (R := R) (S := S) (F := K) (K := K) (M := M) (N := N)
    e ((integralGenericKEquiv e).restrictScalars S) (integralGenericKEquiv_one e)

/-- The determinant ideal in the pulled-back original basis is exactly the
native scalar span of its original determinant ideal, with no scalar factor. -/
theorem integralGenericKEquiv_fixedReference_detIdeal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (K ⊗[R] M)) (e : (S ⊗[R] M) ≃ₗ[S] N) :
    detIdeal (b.map (integralGenericKEquiv e).symm) (canLattice S K N) =
      Submodule.span S (detIdeal b (canLattice R K M) : Set K) := by
  let g := integralGenericKEquiv (K := K) e
  have hb : (b.map g.symm).map g = b := by
    ext i
    simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  have h := ArithCoh.SerreLambda.detIdeal_map_basis
    (b.map g.symm) g (canLattice S K N)
  rw [hb] at h
  calc
    detIdeal (b.map g.symm) (canLattice S K N) =
        detIdeal b ((canLattice S K N).map (g.toLinearMap.restrictScalars S)) := h.symm
    _ = detIdeal b (Submodule.span S (canLattice R K M : Set (K ⊗[R] M))) :=
      congrArg (detIdeal b) (integralGenericKEquiv_canLattice e)
    _ = Submodule.span S (detIdeal b (canLattice R K M) : Set K) :=
      detIdeal_scalarSpan b _

end ArithCoh.Mumford.OriginalS6Divisor
