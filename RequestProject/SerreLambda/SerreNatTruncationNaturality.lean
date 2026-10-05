module

public import RequestProject.SerreLambda.S3BSerreTruncationCore

/-! Naturality of the actual extension/smart-truncation span and its canonical
map to the original homology. The map to homology is an instance of the existing
literal-kernel construction, not a replacement comparison or an assumed square. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

variable {A : Type*} [Category* A] [Abelian A]

/-- The map of the original smart truncations induced by the actual Nat map. -/
def serreNatTruncationMap {D D' : CochainComplex A ℕ} (u : D ⟶ D') (q : ℕ) :
    serreNatTruncation D q ⟶ serreNatTruncation D' q :=
  CochainComplex.truncLEMap (extendMap u ComplexShape.embeddingUpNat) (q : ℤ)

/-- The original canonical inclusions commute with the actual extended map. -/
@[reassoc]
theorem serreNatTruncationι_naturality {D D' : CochainComplex A ℕ}
    (u : D ⟶ D') (q : ℕ) :
    serreNatTruncationMap u q ≫ serreNatTruncationι D' q =
      serreNatTruncationι D q ≫ extendMap u ComplexShape.embeddingUpNat :=
  CochainComplex.ιTruncLE_naturality _ _

/-- Extension coordinates preserve the naturality of the original top term. -/
@[reassoc]
theorem serreNatTruncationTop_naturality {D D' : CochainComplex A ℕ}
    (u : D ⟶ D') (q : ℕ) :
    (serreNatTruncationMap u q).f (q : ℤ) ≫ serreNatTruncationTop D' q =
      serreNatTruncationTop D q ≫ u.f q := by
  have h := congrArg (fun f => f.f (q : ℤ)) (serreNatTruncationι_naturality u q)
  simp only [HomologicalComplex.comp_f] at h
  have he : (extendMap u ComplexShape.embeddingUpNat).f (q : ℤ) =
      (D.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom ≫
        u.f q ≫ (D'.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).inv :=
    extendMap_f u ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl
  rw [he] at h
  have h' := congrArg (fun f => f ≫
    (D'.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom) h
  simpa only [serreNatTruncationTop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h'

/-- The canonical class map from the literal outgoing kernel to original homology. -/
def serreNatKernelHomologyProjection (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d) :
    kernel d ⟶ D.homology q :=
  D.liftCycles (kernel.ι d) (q + 1) (CochainComplex.next ℕ q)
    (by rw [hd]; exact kernel.condition d) ≫ D.homologyπ q

/-- The actual incoming boundary has zero canonical homology class, also at zero. -/
theorem serreNatKernelHomologyProjection_boundary
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0) :
    kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫
      serreNatKernelHomologyProjection D q d hd = 0 := by
  have h : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫
      D.liftCycles (kernel.ι d) (q + 1) (CochainComplex.next ℕ q)
        (by rw [hd]; exact kernel.condition d) =
      D.toCycles ((ComplexShape.up ℕ).prev q) q := by
    apply (cancel_mono (D.iCycles q)).mp
    simp only [Category.assoc, liftCycles_i, kernel.lift_ι, toCycles_i]
  dsimp only [serreNatKernelHomologyProjection]
  rw [← Category.assoc, h, toCycles_comp_homologyπ]

/-- The existing literal-kernel map, specialized to the actual original homology. -/
def serreNatTruncationToHomology (D : CochainComplex A ℕ) (q : ℕ) :
    serreNatTruncation D q ⟶ (single A (.up ℤ) (q : ℤ)).obj (D.homology q) :=
  serreNatTruncationToSingle D q (D.d q (q + 1)) rfl
    (D.d_comp_d _ _ _) (serreNatKernelHomologyProjection D q (D.d q (q + 1)) rfl)
    (serreNatKernelHomologyProjection_boundary D q (D.d q (q + 1)) rfl
      (D.d_comp_d _ _ _))

/-- The top component is the original closed top term's canonical homology class. -/
@[reassoc]
theorem serreNatTruncationToHomology_f_top (D : CochainComplex A ℕ) (q : ℕ) :
    (serreNatTruncationToHomology D q).f (q : ℤ) ≫
        (singleObjXSelf (.up ℤ) (q : ℤ) (D.homology q)).hom =
      D.liftCycles (serreNatTruncationTop D q) (q + 1) (CochainComplex.next ℕ q)
        (serreNatTruncationTop_comp D q (D.d q (q + 1)) rfl) ≫ D.homologyπ q := by
  rw [serreNatTruncationToHomology, serreNatTruncationToSingle_f_top]
  have h : serreNatTruncationCycles D q (D.d q (q + 1)) rfl ≫
      D.liftCycles (kernel.ι (D.d q (q + 1))) (q + 1) (CochainComplex.next ℕ q)
        (kernel.condition _) =
      D.liftCycles (serreNatTruncationTop D q) (q + 1) (CochainComplex.next ℕ q)
        (serreNatTruncationTop_comp D q (D.d q (q + 1)) rfl) := by
    apply (cancel_mono (D.iCycles q)).mp
    simp only [Category.assoc, liftCycles_i, serreNatTruncationCycles_ι]
  simpa only [serreNatKernelHomologyProjection, Category.assoc] using
    congrArg (fun f => f ≫ D.homologyπ q) h

/-- The right arrow is natural for the actual induced original homology map.
No concentration, quasi-isomorphism, or comparison-square premise is needed. -/
@[reassoc]
theorem serreNatTruncationToHomology_naturality {D D' : CochainComplex A ℕ}
    (u : D ⟶ D') (q : ℕ) :
    serreNatTruncationMap u q ≫ serreNatTruncationToHomology D' q =
      serreNatTruncationToHomology D q ≫
        (single A (.up ℤ) (q : ℤ)).map (homologyMap u q) := by
  have h : (serreNatTruncationMap u q).f (q : ℤ) ≫
      D'.liftCycles (serreNatTruncationTop D' q) (q + 1) (CochainComplex.next ℕ q)
        (serreNatTruncationTop_comp D' q (D'.d q (q + 1)) rfl) =
      D.liftCycles (serreNatTruncationTop D q) (q + 1) (CochainComplex.next ℕ q)
        (serreNatTruncationTop_comp D q (D.d q (q + 1)) rfl) ≫ cyclesMap u q := by
    apply (cancel_mono (D'.iCycles q)).mp
    simp only [Category.assoc, liftCycles_i, cyclesMap_i, liftCycles_i_assoc]
    exact serreNatTruncationTop_naturality u q
  apply to_single_hom_ext
  apply (cancel_mono (singleObjXSelf (.up ℤ) (q : ℤ) (D'.homology q)).hom).mp
  simp only [HomologicalComplex.comp_f, single_map_f_self, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [serreNatTruncationToHomology_f_top, serreNatTruncationToHomology_f_top_assoc,
    homologyπ_naturality]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ D'.homologyπ q) h

/-- Postcomposing the canonical homology arrow recovers the existing prescribed
cycle-quotient arrow whenever its independently proved projection identifies it.
The only premise is the actual kernel projection, not a truncation square. -/
theorem serreNatTruncationToHomology_comp_single
    (D : CochainComplex A ℕ) (q : ℕ)
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    {H : A} (π : kernel d ⟶ H)
    (wπ : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (e : D.homology q ⟶ H)
    (hπ : serreNatKernelHomologyProjection D q d hd ≫ e = π) :
    serreNatTruncationToHomology D q ≫ (single A (.up ℤ) (q : ℤ)).map e =
      serreNatTruncationToSingle D q d hd wd π wπ := by
  subst d
  apply to_single_hom_ext
  apply (cancel_mono (singleObjXSelf (.up ℤ) (q : ℤ) H).hom).mp
  simp only [HomologicalComplex.comp_f, single_map_f_self, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [serreNatTruncationToSingle_f_top]
  change (serreNatTruncationToHomology D q).f (q : ℤ) ≫
      (singleObjXSelf (.up ℤ) (q : ℤ) (D.homology q)).hom ≫ e =
    serreNatTruncationCycles D q (D.d q (q + 1)) rfl ≫ π
  rw [← Category.assoc, serreNatTruncationToHomology,
    serreNatTruncationToSingle_f_top, Category.assoc, hπ]

end ArithCoh.SerreLambda
