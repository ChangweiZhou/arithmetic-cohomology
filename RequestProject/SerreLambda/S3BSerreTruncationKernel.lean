module

public import RequestProject.SerreLambda.S3BSerreTruncationCore

/-! The kernel coordinate of the actual canonical smart truncation.
These identities are isolated before substitution of the S3B sheaves. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

namespace ArithCoh.SerreLambda

variable {A : Type*} [Category* A] [Abelian A]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- The upper truncation projection has the prescribed opcycle coordinate
at its boundary. -/
theorem serreTruncGEProjection_opcycles
    (K : HomologicalComplex A c') (e : c.Embedding c') [e.IsTruncGE]
    {j : ι} {j' : ι'} (hj : e.f j = j') (hb : e.BoundaryGE j) :
    (K.πTruncGE e).f j' ≫ (K.truncGEXIsoOpcycles e hj hb).hom = K.pOpcycles j' := by
  simp only [HomologicalComplex.πTruncGE, e.liftExtend_f _ _ hj,
    K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e hj hb,
    HomologicalComplex.truncGEXIsoOpcycles, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The boundary-cycle isomorphism of smart lower truncation retains the
actual canonical inclusion component. -/
theorem serreTruncLECycles_inclusion
    (K : HomologicalComplex A c') (e : c.Embedding c') [e.IsTruncLE]
    {j : ι} {j' : ι'} (hj : e.f j = j') (hb : e.BoundaryLE j) :
    (K.truncLEXIsoCycles e hj hb).hom ≫ K.iCycles j' = (K.ιTruncLE e).f j' := by
  have hb' : e.op.BoundaryGE j := by simpa using hb
  have hp := serreTruncGEProjection_opcycles K.op e.op hj hb'
  have ho : K.op.pOpcycles j' ≫ (K.opcyclesOpIso j').hom = (K.iCycles j').op :=
    (K.sc j').op_pOpcycles_opcyclesOpIso_hom
  have he : (K.truncLEXIsoCycles e hj hb).inv ≫ (K.ιTruncLE e).f j' = K.iCycles j' := by
    calc
      (K.truncLEXIsoCycles e hj hb).inv ≫ (K.ιTruncLE e).f j' =
          (((K.op.πTruncGE e.op).f j' ≫
            (K.op.truncGEXIsoOpcycles e.op hj hb').hom) ≫
              (K.opcyclesOpIso j').hom).unop := by
        simp only [HomologicalComplex.truncLEXIsoCycles,
          HomologicalComplex.ιTruncLE, Iso.trans_inv, Iso.symm_inv,
          unop_comp, Category.assoc]
        rfl
      _ = K.iCycles j' := by rw [hp, ho]; rfl
  rw [← cancel_epi (K.truncLEXIsoCycles e hj hb).inv,
    Iso.inv_hom_id_assoc, he]

/-- Canonical cycles agree with the literal outgoing kernel. -/
def serreCochainCyclesKernelIso (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    D.cycles q ≅ kernel d := by
  subst d
  exact (D.cyclesIsKernel (i := q) (j := q + 1) (CochainComplex.next ℕ q)).conePointUniqueUpToIso
    (t := KernelFork.ofι (kernel.ι (D.d q (q + 1))) (kernel.condition _))
    (kernelIsKernel (D.d q (q + 1)))

@[reassoc]
theorem serreCochainCyclesKernelIso_hom_ι (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    (serreCochainCyclesKernelIso D q d hd).hom ≫ kernel.ι d = D.iCycles q := by
  subst d
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The smart-truncation top term is the literal outgoing kernel of the
original nonnegative complex, including in degree zero. -/
def serreNatTruncationCyclesIso (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    (serreNatTruncation D q).X (q : ℤ) ≅ kernel d :=
  (D.extend ComplexShape.embeddingUpNat).truncLEXIsoCycles
    (ComplexShape.embeddingUpIntLE (q : ℤ)) (i := 0) (by simp)
      ((ComplexShape.boundaryLE_embeddingUpIntLE_iff (q : ℤ) 0).mpr rfl) ≪≫
    D.extendCyclesIso ComplexShape.embeddingUpNat (j := q) (j' := (q : ℤ)) rfl ≪≫
      serreCochainCyclesKernelIso D q d hd

/-- The kernel isomorphism is exactly the actual lift used to construct
the right arrow; its identification does not change that arrow. -/
theorem serreNatTruncationCyclesIso_hom (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    (serreNatTruncationCyclesIso D q d hd).hom = serreNatTruncationCycles D q d hd := by
  apply (cancel_mono (kernel.ι d)).mp
  rw [serreNatTruncationCycles_ι]
  simp only [serreNatTruncationCyclesIso, Iso.trans_hom, Category.assoc,
    serreCochainCyclesKernelIso_hom_ι, HomologicalComplex.extendCyclesIso_hom_iCycles]
  rw [← Category.assoc, serreTruncLECycles_inclusion
    (D.extend ComplexShape.embeddingUpNat) (ComplexShape.embeddingUpIntLE (q : ℤ))
      (j := 0) (j' := (q : ℤ)) (by simp)
      ((ComplexShape.boundaryLE_embeddingUpIntLE_iff (q : ℤ) 0).mpr rfl)]
  rfl

/-- The actual literal kernel lift at the smart-truncation boundary is an
isomorphism, so every evaluation functor preserves this particular map. -/
theorem serreNatTruncationCycles_isIso (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    IsIso (serreNatTruncationCycles D q d hd) := by
  rw [← serreNatTruncationCyclesIso_hom]
  infer_instance

/-- Below the truncation boundary the actual inclusion component is an
isomorphism. This is proved from its defining extension map. -/
theorem serreTruncLE_isIso_f
    (K : HomologicalComplex A c') (e : c.Embedding c') [e.IsTruncLE]
    {j : ι} {j' : ι'} (hj : e.f j = j') (hb : ¬ e.BoundaryLE j) :
    IsIso ((K.ιTruncLE e).f j') := by
  change IsIso ((K.op.πTruncGE e.op).f j').unop
  haveI : IsIso ((K.op.πTruncGE e.op).f j') := by
    dsimp only [HomologicalComplex.πTruncGE]
    rw [e.op.isIso_liftExtend_f_iff _ _ hj]
    exact K.op.isIso_restrictionToTruncGE' e.op j (by simpa using hb)
  infer_instance

/-- Every component strictly below codimension of the actual left arrow
is an isomorphism, including negative integer degrees. -/
theorem serreNatTruncationι_isIso_f (D : CochainComplex A ℕ) (q : ℕ)
    (i : ℤ) (hi : i < (q : ℤ)) : IsIso ((serreNatTruncationι D q).f i) := by
  obtain ⟨m, hm⟩ := Int.le.dest (le_of_lt hi)
  have he : (ComplexShape.embeddingUpIntLE (q : ℤ)).f m = i := by
    change (q : ℤ) - (m : ℤ) = i
    omega
  have hb : ¬ (ComplexShape.embeddingUpIntLE (q : ℤ)).BoundaryLE m := by
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]
    omega
  exact serreTruncLE_isIso_f (D.extend ComplexShape.embeddingUpNat)
    (ComplexShape.embeddingUpIntLE (q : ℤ)) he hb

end ArithCoh.SerreLambda
