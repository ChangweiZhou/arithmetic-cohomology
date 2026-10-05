module

public import RequestProject.SerreLambda.S3BSerreTruncationCore
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Evaluation commutes with the actual extension by zero of a nonnegative
complex. This uses only preservation of zero morphisms, and identifies the
canonical class of each literal cycle. No preservation of homology by the
evaluation functor is asserted. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] (D : CochainComplex A ℕ)

/-- The actual evaluated integer-indexed extension. -/
abbrev serreMapExtendedComplex : CochainComplex B ℤ :=
  (F.mapHomologicalComplex (.up ℤ)).obj (D.extend ComplexShape.embeddingUpNat)

/-- The original evaluated nonnegative complex. -/
abbrev serreMapNatComplex : CochainComplex B ℕ :=
  (F.mapHomologicalComplex (.up ℕ)).obj D

/-- Negative coordinates of the original extension are zero. -/
theorem serreExtend_isZero_neg (n : ℤ) (hn : n < 0) :
    IsZero ((D.extend ComplexShape.embeddingUpNat).X n) := by
  apply D.isZero_extend_X ComplexShape.embeddingUpNat n
  intro q
  change (q : ℤ) ≠ n
  omega

/-- Coordinate comparison, using the canonical extension coordinates on
the image and the unique zero-object isomorphism outside the image. -/
def serreMapExtendXIso (n : ℤ) :
    (serreMapExtendedComplex F D).X n ≅
      ((serreMapNatComplex F D).extend ComplexShape.embeddingUpNat).X n := by
  cases n with
  | ofNat q =>
      exact F.mapIso (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl) ≪≫
        ((serreMapNatComplex F D).extendXIso ComplexShape.embeddingUpNat
          (i := q) (i' := (q : ℤ)) rfl).symm
  | negSucc q =>
      exact IsZero.iso
        (F.map_isZero (serreExtend_isZero_neg D (Int.negSucc q) (by omega)))
        (serreExtend_isZero_neg (serreMapNatComplex F D) (Int.negSucc q) (by omega))

@[simp]
theorem serreMapExtendXIso_ofNat (q : ℕ) :
    serreMapExtendXIso F D (q : ℤ) =
      F.mapIso (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl) ≪≫
        ((serreMapNatComplex F D).extendXIso ComplexShape.embeddingUpNat
          (i := q) (i' := (q : ℤ)) rfl).symm := rfl

/-- Applying a zero-preserving functor commutes with this particular
extension by zero, via its actual coordinate comparison. -/
def serreMapExtendIso :
    serreMapExtendedComplex F D ≅
      (serreMapNatComplex F D).extend ComplexShape.embeddingUpNat := by
  refine Hom.isoOfComponents (serreMapExtendXIso F D) ?_
  intro i j hij
  cases i with
  | ofNat i =>
      cases j with
      | ofNat j =>
          dsimp only [serreMapExtendXIso, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom, serreMapExtendedComplex,
            Functor.mapHomologicalComplex_obj_d]
          rw [D.extend_d_eq ComplexShape.embeddingUpNat (i := i) (j := j)
              (i' := Int.ofNat i) (j' := Int.ofNat j) rfl rfl,
            (serreMapNatComplex F D).extend_d_eq ComplexShape.embeddingUpNat
              (i := i) (j := j) (i' := Int.ofNat i) (j' := Int.ofNat j) rfl rfl]
          simp only [serreMapNatComplex, Functor.mapHomologicalComplex_obj_d,
            Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
            Iso.map_inv_hom_id_assoc]
      | negSucc j =>
          exact (serreExtend_isZero_neg (serreMapNatComplex F D)
            (Int.negSucc j) (by omega)).eq_of_tgt _ _
  | negSucc i =>
      exact (F.map_isZero (serreExtend_isZero_neg D
        (Int.negSucc i) (by omega))).eq_of_src _ _

/-- Normalization of the comparison on every original coordinate. -/
@[simp]
theorem serreMapExtendIso_hom_f (q : ℕ) :
    (serreMapExtendIso F D).hom.f (q : ℤ) =
      F.map (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).hom ≫
        ((serreMapNatComplex F D).extendXIso ComplexShape.embeddingUpNat
          (i := q) (i' := (q : ℤ)) rfl).inv := rfl

@[reassoc (attr := simp)]
theorem serreMapExtendIso_hom_f_comp (q : ℕ) :
    (serreMapExtendIso F D).hom.f (q : ℤ) ≫
        ((serreMapNatComplex F D).extendXIso ComplexShape.embeddingUpNat
          (i := q) (i' := (q : ℤ)) rfl).hom =
      F.map (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).hom := by
  simp only [serreMapExtendIso_hom_f, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Actual cycles after evaluation and extension, in an original degree. -/
def serreMapExtendCyclesIso (q : ℕ) :
    (serreMapExtendedComplex F D).cycles (q : ℤ) ≅
      (serreMapNatComplex F D).cycles q :=
  cyclesMapIso (serreMapExtendIso F D) (q : ℤ) ≪≫
    (serreMapNatComplex F D).extendCyclesIso ComplexShape.embeddingUpNat
      (j := q) (j' := (q : ℤ)) rfl

/-- Actual homology after evaluation and extension, in an original degree. -/
def serreMapExtendHomologyIso (q : ℕ) :
    (serreMapExtendedComplex F D).homology (q : ℤ) ≅
      (serreMapNatComplex F D).homology q :=
  homologyMapIso (serreMapExtendIso F D) (q : ℤ) ≪≫
    (serreMapNatComplex F D).extendHomologyIso ComplexShape.embeddingUpNat
      (j := q) (j' := (q : ℤ)) rfl

@[reassoc (attr := simp)]
theorem serreMapExtendCyclesIso_hom_iCycles (q : ℕ) :
    (serreMapExtendCyclesIso F D q).hom ≫ (serreMapNatComplex F D).iCycles q =
      (serreMapExtendedComplex F D).iCycles (q : ℤ) ≫
        F.map (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).hom := by
  simp only [serreMapExtendCyclesIso, Iso.trans_hom, cyclesMapIso_hom,
    Category.assoc, extendCyclesIso_hom_iCycles]
  rw [← Category.assoc, cyclesMap_i, Category.assoc,
    serreMapExtendIso_hom_f_comp]

/-- The homology comparison preserves the canonical projection from cycles. -/
@[reassoc (attr := simp)]
theorem serreMapExtendHomologyIso_projection (q : ℕ) :
    (serreMapExtendedComplex F D).homologyπ (q : ℤ) ≫
        (serreMapExtendHomologyIso F D q).hom =
      (serreMapExtendCyclesIso F D q).hom ≫
        (serreMapNatComplex F D).homologyπ q := by
  simp only [serreMapExtendHomologyIso, serreMapExtendCyclesIso,
    Iso.trans_hom, homologyMapIso_hom, cyclesMapIso_hom, Category.assoc,
    homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom]

/-- Exactness transfers to the actual evaluated extension in every original
degree, including degree zero. -/
theorem serreMapExtendedComplex_exactAt_iff (q : ℕ) :
    (serreMapExtendedComplex F D).ExactAt (q : ℤ) ↔
      (serreMapNatComplex F D).ExactAt q := by
  simp only [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (serreMapExtendHomologyIso F D q).isZero_iff

/-- The actual evaluated extension is exact in every negative degree. -/
theorem serreMapExtendedComplex_exactAt_neg (q : ℤ) (hq : q < 0) :
    (serreMapExtendedComplex F D).ExactAt q := by
  apply ExactAt.of_iso _ (serreMapExtendIso F D).symm
  apply (serreMapNatComplex F D).extend_exactAt ComplexShape.embeddingUpNat q
  intro n
  change (n : ℤ) ≠ q
  omega

/-- Concentration of the evaluated nonnegative row transfers to all
integer degrees of the actual evaluated extension. -/
theorem serreMapExtendedComplex_exactAt_of_ne (c : ℕ)
    (h : ∀ q : ℕ, q ≠ c → (serreMapNatComplex F D).ExactAt q)
    (n : ℤ) (hn : n ≠ (c : ℤ)) :
    (serreMapExtendedComplex F D).ExactAt n := by
  cases n with
  | ofNat n =>
      apply (serreMapExtendedComplex_exactAt_iff F D n).mpr
      apply h n
      intro hnc
      subst n
      exact hn rfl
  | negSucc n =>
      exact serreMapExtendedComplex_exactAt_neg F D (Int.negSucc n) (by omega)

/-- A literal original cycle is still closed after applying the functor. -/
theorem serreMapNatCycle_closed {W : A} (q : ℕ) (k : W ⟶ D.X q)
    (hk : k ≫ D.d q (q + 1) = 0) :
    F.map k ≫ (serreMapNatComplex F D).d q (q + 1) = 0 := by
  change F.map k ≫ F.map (D.d q (q + 1)) = 0
  rw [← F.map_comp, hk, F.map_zero]

/-- A literal original cycle is closed in the actual evaluated extension. -/
theorem serreMapExtendedCycle_closed {W : A} (q : ℕ) (k : W ⟶ D.X q)
    (hk : k ≫ D.d q (q + 1) = 0) :
    F.map (k ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).inv) ≫
      (serreMapExtendedComplex F D).d (q : ℤ) ((q + 1 : ℕ) : ℤ) = 0 := by
  change F.map (k ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).inv) ≫
    F.map ((D.extend ComplexShape.embeddingUpNat).d (q : ℤ) ((q + 1 : ℕ) : ℤ)) = 0
  rw [← F.map_comp, D.extend_d_eq ComplexShape.embeddingUpNat
    (i := q) (j := q + 1) (i' := (q : ℤ)) (j' := ((q + 1 : ℕ) : ℤ)) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hk, zero_comp, F.map_zero]

/-- Canonical class of the original literal cycle in the actual evaluated
integer-indexed extension. -/
def serreMapExtendedCycleClass {W : A} (q : ℕ) (k : W ⟶ D.X q)
    (hk : k ≫ D.d q (q + 1) = 0) :
    F.obj W ⟶ (serreMapExtendedComplex F D).homology (q : ℤ) :=
  (serreMapExtendedComplex F D).liftCycles
    (F.map (k ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).inv))
    ((q + 1 : ℕ) : ℤ) (by simp)
    (serreMapExtendedCycle_closed F D q k hk) ≫
      (serreMapExtendedComplex F D).homologyπ (q : ℤ)

/-- The extension comparison sends the canonical class of the very same
evaluated literal cycle to its original canonical class. This applies in
degree zero and can be composed with the affine Serre projection formula. -/
@[reassoc]
theorem serreMapExtendHomologyIso_literal_projection {W : A}
    (q : ℕ) (k : W ⟶ D.X q) (hk : k ≫ D.d q (q + 1) = 0) :
    serreMapExtendedCycleClass F D q k hk ≫
        (serreMapExtendHomologyIso F D q).hom =
      (serreMapNatComplex F D).liftCycles (F.map k) (q + 1)
        (CochainComplex.next ℕ q) (serreMapNatCycle_closed F D q k hk) ≫
          (serreMapNatComplex F D).homologyπ q := by
  let z := (serreMapExtendedComplex F D).liftCycles
    (F.map (k ≫ (D.extendXIso ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl).inv))
    ((q + 1 : ℕ) : ℤ) (by simp)
    (serreMapExtendedCycle_closed F D q k hk)
  have hz : z ≫ (serreMapExtendCyclesIso F D q).hom =
      (serreMapNatComplex F D).liftCycles (F.map k) (q + 1)
        (CochainComplex.next ℕ q) (serreMapNatCycle_closed F D q k hk) := by
    apply (cancel_mono ((serreMapNatComplex F D).iCycles q)).mp
    simp only [Category.assoc, serreMapExtendCyclesIso_hom_iCycles,
      z, HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i,
      Functor.map_comp, Iso.map_inv_hom_id, Category.comp_id]
  change (z ≫ (serreMapExtendedComplex F D).homologyπ (q : ℤ)) ≫
    (serreMapExtendHomologyIso F D q).hom = _
  rw [Category.assoc, serreMapExtendHomologyIso_projection, ← Category.assoc, hz]

end ArithCoh.SerreLambda
