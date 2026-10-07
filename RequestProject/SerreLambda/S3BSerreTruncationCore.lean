module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Single

/-! Typed construction of the actual smart-truncation comparison. The only
map to the target is the supplied quotient of the literal outgoing kernel. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace ArithCoh.SerreLambda

variable {A : Type*} [Category* A] [Abelian A]

/-- The original nonnegative cochain complex, extended by zero and smartly
truncated in the supplied degree. -/
def serreNatTruncation (D : CochainComplex A ℕ) (q : ℕ) : CochainComplex A ℤ :=
  CochainComplex.truncLE (D.extend ComplexShape.embeddingUpNat) (q : ℤ)

/-- The canonical inclusion into the extension of the original complex. -/
def serreNatTruncationι (D : CochainComplex A ℕ) (q : ℕ) :
    serreNatTruncation D q ⟶ D.extend ComplexShape.embeddingUpNat :=
  CochainComplex.ιTruncLE (D.extend ComplexShape.embeddingUpNat) (q : ℤ)

/-- Transport the canonical inclusion to the original top term. -/
def serreNatTruncationTop (D : CochainComplex A ℕ) (q : ℕ) :
    (serreNatTruncation D q).X (q : ℤ) ⟶ D.X q :=
  (serreNatTruncationι D q).f (q : ℤ) ≫
    (D.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom

/-- The top component lands in the literal outgoing kernel. This follows
from the support of smart truncation and the canonical inclusion's square. -/
theorem serreNatTruncationTop_comp
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    serreNatTruncationTop D q ≫ d = 0 := by
  let DZ := D.extend ComplexShape.embeddingUpNat
  let T := serreNatTruncation D q
  let a := serreNatTruncationι D q
  have hz : IsZero (T.X ((q + 1 : ℕ) : ℤ)) :=
    CochainComplex.isZero_of_isStrictlyLE (CochainComplex.truncLE DZ (q : ℤ)) (q : ℤ)
      ((q + 1 : ℕ) : ℤ) (by omega)
  have ha : a.f (q : ℤ) ≫ DZ.d (q : ℤ) ((q + 1 : ℕ) : ℤ) = 0 := by
    rw [a.comm, hz.eq_of_tgt (T.d (q : ℤ) ((q + 1 : ℕ) : ℤ)) 0, zero_comp]
  have he := D.extend_d_eq ComplexShape.embeddingUpNat
    (i := q) (j := q + 1) (i' := (q : ℤ)) (j' := ((q + 1 : ℕ) : ℤ)) rfl rfl
  have ht := congrArg (fun f => f ≫
    (D.extendXIso ComplexShape.embeddingUpNat (i := q + 1) rfl).hom) ha
  simpa only [DZ, he, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    zero_comp, hd, serreNatTruncationTop, a] using ht

/-- The chosen map into cycles is the kernel lift of the actual top
component of the canonical truncation inclusion. -/
def serreNatTruncationCycles (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    (serreNatTruncation D q).X (q : ℤ) ⟶ kernel d :=
  kernel.lift d (serreNatTruncationTop D q) (serreNatTruncationTop_comp D q d hd)

@[reassoc]
theorem serreNatTruncationCycles_ι (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    serreNatTruncationCycles D q d hd ≫ kernel.ι d = serreNatTruncationTop D q :=
  kernel.lift_ι _ _ _

/-- In positive degree the incoming map is precisely the transported
original incoming differential lifted into its actual outgoing kernel. -/
theorem serreNatTruncationCycles_incoming_succ
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X (q + 1) ⟶ D.X (q + 1 + 1))
    (hd : D.d (q + 1) (q + 1 + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev (q + 1)) (q + 1) ≫ d = 0)
    (i : ℤ)
    (hi : ComplexShape.embeddingUpNat.f ((ComplexShape.up ℕ).prev (q + 1)) = i) :
    (serreNatTruncation D (q + 1)).d i ((q + 1 : ℕ) : ℤ) ≫
        serreNatTruncationCycles D (q + 1) d hd =
      (serreNatTruncationι D (q + 1)).f i ≫
        (D.extendXIso ComplexShape.embeddingUpNat hi).hom ≫
          kernel.lift d (D.d ((ComplexShape.up ℕ).prev (q + 1)) (q + 1)) wd := by
  apply (cancel_mono (kernel.ι d)).mp
  simp only [Category.assoc, serreNatTruncationCycles_ι, kernel.lift_ι]
  dsimp only [serreNatTruncationTop]
  rw [← Category.assoc, ← HomologicalComplex.Hom.comm,
    D.extend_d_eq ComplexShape.embeddingUpNat
      (i := (ComplexShape.up ℕ).prev (q + 1)) (j := q + 1)
      (i' := i) (j' := ((q + 1 : ℕ) : ℤ)) hi rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In degree zero the incoming map to literal cycles is zero because the
original extended complex vanishes in negative degree. -/
theorem serreNatTruncationCycles_incoming_zero
    (D : CochainComplex A ℕ) (d : D.X 0 ⟶ D.X 1)
    (hd : D.d 0 1 = d) (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i 0) :
    (serreNatTruncation D 0).d i 0 ≫ serreNatTruncationCycles D 0 d hd = 0 := by
  have hz : IsZero ((serreNatTruncation D 0).X i) :=
    CochainComplex.isZero_of_isStrictlyGE
      (CochainComplex.truncLE (D.extend ComplexShape.embeddingUpNat) 0) 0 i (by
        change i + 1 = 0 at hi
        omega)
  exact hz.eq_of_src _ _

/-- Any literal cycle quotient annihilating the original boundaries
annihilates the incoming smart-truncation differential, including at zero. -/
theorem serreNatTruncationCycles_comp_incoming
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    {H : A} (π : kernel d ⟶ H)
    (wπ : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i (q : ℤ)) :
    (serreNatTruncation D q).d i (q : ℤ) ≫
      (serreNatTruncationCycles D q d hd ≫ π) = 0 := by
  cases q with
  | zero =>
      have hz := serreNatTruncationCycles_incoming_zero D d hd i hi
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ π) hz).trans (by simp))
  | succ q =>
      have hi' : ComplexShape.embeddingUpNat.f ((ComplexShape.up ℕ).prev (q + 1)) = i := by
        change (((ComplexShape.up ℕ).prev (q + 1) : ℕ) : ℤ) = i
        rw [CochainComplex.prev_nat_succ]
        change i + 1 = ((q + 1 : ℕ) : ℤ) at hi
        omega
      rw [← Category.assoc,
        serreNatTruncationCycles_incoming_succ D q d hd wd i hi',
        Category.assoc, Category.assoc, wπ, comp_zero, comp_zero]

/-- The canonical map to the single complex is built from the prescribed
literal cycle projection, with no inverse to a quasi-isomorphism. -/
def serreNatTruncationToSingle
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    {H : A} (π : kernel d ⟶ H)
    (wπ : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0) :
    serreNatTruncation D q ⟶ (single A (.up ℤ) (q : ℤ)).obj H :=
  mkHomToSingle (serreNatTruncationCycles D q d hd ≫ π)
    (serreNatTruncationCycles_comp_incoming D q d hd wd π wπ)

/-- The top component is exactly the prescribed actual cycle projection,
after the standard single-object normalization. -/
theorem serreNatTruncationToSingle_f_top
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    {H : A} (π : kernel d ⟶ H)
    (wπ : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0) :
    (serreNatTruncationToSingle D q d hd wd π wπ).f (q : ℤ) ≫
        (singleObjXSelf (.up ℤ) (q : ℤ) H).hom =
      serreNatTruncationCycles D q d hd ≫ π := by
  simp only [serreNatTruncationToSingle, mkHomToSingle_f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end ArithCoh.SerreLambda
