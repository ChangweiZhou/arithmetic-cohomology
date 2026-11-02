module

public import RequestProject.SerreLambda.S3BSerreCechComponents

/-! The differential matrix of the genuine sheaf-Cech total.  Its only
nonzero blocks are the original Cech step and the signed sheaf step. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves

namespace ArithCoh.SerreLambda
namespace SerreCechTotalCoordinates

variable {R : Type} [CommRing R]
variable (K : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))

/-- The original outer differential, with only total-degree transport. -/
def outerStep (k p : ℤ) : component K k p ⟶ component K (k + 1) (p + 1) :=
  (K.d p (p + 1)).f (k - p) ≫
    (K.XXIsoOfEq _ _ _ rfl (by omega)).hom

/-- The original inner differential, before applying its Cech-degree sign. -/
def innerStep (k p : ℤ) : component K k p ⟶ component K (k + 1) p :=
  (K.X p).d (k - p) ((k + 1) - p)

/-- Mathlib's actual total differential has both prescribed summands. -/
theorem inclusion_d (k p : ℤ) :
    inclusion K k p ≫ (K.total (ComplexShape.up ℤ)).d k (k + 1) =
      outerStep K k p ≫ inclusion K (k + 1) (p + 1) +
      p.negOnePow • (innerStep K k p ≫ inclusion K (k + 1) p) := by
  simp only [inclusion, HomologicalComplex₂.total_d, Preadditive.comp_add]
  rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [K.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
    (k - p) (k + 1) (by dsimp; omega)]
  rw [K.d₂_eq (ComplexShape.up ℤ) p
    (show (ComplexShape.up ℤ).Rel (k - p) ((k + 1) - p) from by dsimp; omega)
    (k + 1) (by dsimp; omega)]
  change (1 : ℤˣ) • ((K.d p (p + 1)).f (k - p) ≫ _) +
    p.negOnePow • ((K.X p).d (k - p) ((k + 1) - p) ≫ _) = _
  simp only [one_smul, outerStep, innerStep, Category.assoc,
    HomologicalComplex₂.XXIsoOfEq_hom_ιTotal]

/-- Projecting the differential retains both blocks, with the sheaf sign intact. -/
theorem inclusion_d_projection (k p q : ℤ) :
    inclusion K k p ≫ (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫
      projection K (k + 1) q =
    outerStep K k p ≫ inclusion K (k + 1) (p + 1) ≫ projection K (k + 1) q +
    p.negOnePow •
      (innerStep K k p ≫ inclusion K (k + 1) p ≫ projection K (k + 1) q) := by
  rw [← Category.assoc, inclusion_d, Preadditive.add_comp, Linear.units_smul_comp]
  simp only [Category.assoc]

/-- The diagonal block is exactly the original inner differential with `(-1)^p`. -/
theorem inclusion_d_projection_self (k p : ℤ) :
    inclusion K k p ≫ (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫
      projection K (k + 1) p = p.negOnePow • innerStep K k p := by
  rw [inclusion_d_projection]
  rw [inclusion_projection_ne K (k + 1) (p + 1) p (by omega),
    inclusion_projection_self]
  simp only [comp_zero, zero_add, Category.comp_id]

/-- The next Cech block is exactly the original outer differential. -/
theorem inclusion_d_projection_next (k p : ℤ) :
    inclusion K k p ≫ (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫
      projection K (k + 1) (p + 1) = outerStep K k p := by
  rw [inclusion_d_projection]
  rw [inclusion_projection_self,
    inclusion_projection_ne K (k + 1) p (p + 1) (by omega)]
  simp only [Category.comp_id, comp_zero, smul_zero, add_zero]

/-- The next outer block is the original outer map followed only by degree transport. -/
theorem outerStep_projection_next (k p q : ℤ) (hpq : p + 1 = q) :
    outerStep K k p ≫ inclusion K (k + 1) (p + 1) ≫ projection K (k + 1) q =
      (K.d p q).f (k - p) ≫ (K.XXIsoOfEq _ _ _ rfl (by omega)).hom := by
  subst q
  simp only [inclusion_projection_self, Category.comp_id, outerStep]

/-- No other Cech-coordinate blocks occur in the actual total differential. -/
theorem inclusion_d_projection_eq_zero (k p q : ℤ)
    (hinner : p ≠ q) (houter : p + 1 ≠ q) :
    inclusion K k p ≫ (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫
      projection K (k + 1) q = 0 := by
  rw [inclusion_d_projection]
  rw [inclusion_projection_ne K (k + 1) (p + 1) q houter,
    inclusion_projection_ne K (k + 1) p q hinner]
  simp only [comp_zero, smul_zero, add_zero]

/-- On finite Cech coordinates, extraction of `d` is the finite sum of these two blocks. -/
theorem d_projection_finite (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (k q : ℤ) :
    (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫ projection K (k + 1) q =
      ∑ p : Fin (N + 1), projection K k (p : ℤ) ≫
        (outerStep K k (p : ℤ) ≫ inclusion K (k + 1) ((p : ℤ) + 1) ≫
          projection K (k + 1) q +
        (p : ℤ).negOnePow • (innerStep K k (p : ℤ) ≫ inclusion K (k + 1) (p : ℤ) ≫
          projection K (k + 1) q)) := by
  calc
    _ = (∑ p : Fin (N + 1), projection K k (p : ℤ) ≫ inclusion K k (p : ℤ)) ≫
        (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫ projection K (k + 1) q := by
      rw [finite_reconstruction K N hzero k, Category.id_comp]
    _ = _ := by
      simp only [Preadditive.sum_comp, Category.assoc, inclusion_d_projection]

/-- Extraction has a finite Cech contribution and one signed sheaf contribution. -/
theorem d_projection_finite_explicit (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (k : ℤ) (q : Fin (N + 1)) :
    (K.total (ComplexShape.up ℤ)).d k (k + 1) ≫ projection K (k + 1) (q : ℤ) =
      (∑ p : Fin (N + 1), projection K k (p : ℤ) ≫ outerStep K k (p : ℤ) ≫
        inclusion K (k + 1) ((p : ℤ) + 1) ≫ projection K (k + 1) (q : ℤ)) +
      (q : ℤ).negOnePow • (projection K k (q : ℤ) ≫ innerStep K k (q : ℤ)) := by
  rw [d_projection_finite K N hzero]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single q]
  · rw [inclusion_projection_self]
    simp only [Category.comp_id]
  · intro p hp hpq
    have hpq' : (p : ℤ) ≠ (q : ℤ) := by
      intro h
      apply hpq
      apply Fin.ext
      omega
    rw [inclusion_projection_ne K (k + 1) (p : ℤ) (q : ℤ) hpq']
    simp only [comp_zero, smul_zero]
  · simp

variable {K}
variable {L : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
variable (φ : K ⟶ L)

/-- A bicomplex map on the unchanged summand of total degree `k`. -/
def componentMap (k p : ℤ) : component K k p ⟶ component L k p :=
  (φ.f p).f (k - p)

@[reassoc]
theorem inclusion_totalMap (k p : ℤ) :
    inclusion K k p ≫ (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)).f k =
      componentMap φ k p ≫ inclusion L k p := by
  simp only [inclusion, componentMap, HomologicalComplex₂.ιTotal_map]

/-- Universal-property extraction commutes with the genuine total map. -/
@[reassoc]
theorem totalMap_projection (k p : ℤ) :
    (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)).f k ≫ projection L k p =
      projection K k p ≫ componentMap φ k p := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  have hb : b = k - a := by
    change a + b = k at hab
    omega
  subst b
  change inclusion K k a ≫ _ = inclusion K k a ≫ _
  rw [← Category.assoc, inclusion_totalMap, Category.assoc]
  by_cases h : a = p
  · subst a
    simp only [inclusion_projection_self, inclusion_projection_self_assoc,
      Category.comp_id]
  · rw [inclusion_projection_ne L k a p h,
      inclusion_projection_ne_assoc K k a p h]
    simp only [comp_zero, zero_comp]

/-- The existing extension transports maps by the existing extension isomorphisms. -/
theorem extendMap_f_hom {C D : CochainComplex (ModuleCat R) ℕ} (f : C ⟶ D) (p : ℕ) :
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f (p : ℤ) ≫
      (D.extendXIso ComplexShape.embeddingUpNat rfl).hom =
    (C.extendXIso ComplexShape.embeddingUpNat rfl).hom ≫ f.f p := by
  rw [HomologicalComplex.extendMap_f f ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem extend_d_conjugate (C : CochainComplex (ModuleCat R) ℕ) (p q : ℕ) :
    (C.extendXIso ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
      (C.extend ComplexShape.embeddingUpNat).d (p : ℤ) (q : ℤ) ≫
      (C.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom = C.d p q := by
  rw [C.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]


end SerreCechTotalCoordinates

variable (R : Type) [CommRing R] (N : ℕ)

/-- The named actual total has exactly the existing bicomplex total differential. -/
theorem serreCechTotal_d_eq_actual
    (J : CochainComplex (space R N).Modules ℤ) (k l : ℤ) :
    (serreCechTotal R N J).d k l =
      (((serreCechBicomplexFunctor R N).obj J).total (ComplexShape.up ℤ)).d k l := rfl

/-- The actual sheaf differential acts on the original natural-degree Cech cochains. -/
def serreCechComponentSheafDifferential
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N J k p ⟶ serreCechComponent R N J (k + 1) p :=
  ((serreSheafCechFunctor R N).map (J.d (k - (p : ℤ)) ((k + 1) - (p : ℤ)))).f p.val

/-- Extension transport of the unchanged sheaf differential. -/
theorem serreCechComponentIso_innerStep
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p : Fin (N + 1)) :
    SerreCechTotalCoordinates.innerStep ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ) ≫
      (serreCechComponentIso R N J (k + 1) p).hom =
    (serreCechComponentIso R N J k p).hom ≫ serreCechComponentSheafDifferential R N J k p := by
  exact SerreCechTotalCoordinates.extendMap_f_hom
    ((serreSheafCechFunctor R N).map (J.d (k - (p : ℤ)) ((k + 1) - (p : ℤ)))) p.val

/-- The Cech contribution is the original outer differential transported to finite coordinates. -/
def serreCechComponentCechBlock
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p q : Fin (N + 1)) :
    serreCechComponent R N J k p ⟶ serreCechComponent R N J (k + 1) q :=
  (serreCechComponentIso R N J k p).inv ≫
    SerreCechTotalCoordinates.outerStep ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ) ≫
    SerreCechTotalCoordinates.inclusion ((serreCechBicomplexFunctor R N).obj J)
      (k + 1) ((p : ℤ) + 1) ≫
    SerreCechTotalCoordinates.projection ((serreCechBicomplexFunctor R N).obj J)
      (k + 1) (q : ℤ) ≫ (serreCechComponentIso R N J (k + 1) q).hom

/-- Changing only an equal sheaf degree commutes with the existing extension isomorphism. -/
theorem serreCech_extendXIso_transport
    (J : CochainComplex (space R N).Modules ℤ) (m m' : ℤ) (h : m = m')
    (q : Fin (N + 1)) :
    (((serreCechBicomplexFunctor R N).obj J).XXIsoOfEq _ _ _
      (rfl : (q : ℤ) = (q : ℤ)) h).hom ≫
      (((serreSheafCechFunctor R N).obj (J.X m')).extendXIso
        ComplexShape.embeddingUpNat (i := q.val) rfl).hom =
    (((serreSheafCechFunctor R N).obj (J.X m)).extendXIso
      ComplexShape.embeddingUpNat (i := q.val) rfl).hom ≫
      eqToHom (congrArg (fun a : ℤ => ((serreSheafCechFunctor R N).obj (J.X a)).X q.val) h) := by
  subst m'
  simp only [HomologicalComplex₂.XXIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
    eqToHom_refl, Category.comp_id]

/-- The next Cech block is the original natural-degree Cech differential with equal-column transport. -/
theorem serreCechComponentCechBlock_next
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p q : Fin (N + 1))
    (hpq : (p : ℤ) + 1 = (q : ℤ)) :
    serreCechComponentCechBlock R N J k p q =
      ((serreSheafCechFunctor R N).obj (J.X (k - (p : ℤ)))).d p.val q.val ≫
        eqToHom (congrArg
          (fun a : ℤ => ((serreSheafCechFunctor R N).obj (J.X a)).X q.val)
          (show k - (p : ℤ) = (k + 1) - (q : ℤ) from by omega)) := by
  have houter := congrArg (fun t => (serreCechComponentIso R N J k p).inv ≫ t ≫
    (serreCechComponentIso R N J (k + 1) q).hom)
    (SerreCechTotalCoordinates.outerStep_projection_next
      ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ) (q : ℤ) hpq)
  simp only [Category.assoc] at houter
  unfold serreCechComponentCechBlock
  rw [houter]
  simp only [serreCechComponentIso]
  rw [serreCech_extendXIso_transport R N J (k - (p : ℤ))
    ((k + 1) - (q : ℤ)) (by omega) q]
  change _ ≫ (((serreSheafCechFunctor R N).obj (J.X (k - (p : ℤ)))).extend
    ComplexShape.embeddingUpNat).d (p : ℤ) (q : ℤ) ≫ _ ≫ _ = _
  rw [SerreCechTotalCoordinates.extend_d_conjugate_assoc]

/-- Only the next Cech degree contributes to the Cech part. -/
theorem serreCechComponentCechBlock_eq_zero
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p q : Fin (N + 1))
    (hpq : (p : ℤ) + 1 ≠ (q : ℤ)) :
    serreCechComponentCechBlock R N J k p q = 0 := by
  simp only [serreCechComponentCechBlock,
    SerreCechTotalCoordinates.inclusion_projection_ne_assoc _ _ _ _ hpq,
    comp_zero, zero_comp]

/-- The projected actual differential is Cech plus the signed original sheaf differential. -/
theorem serreCechTotal_d_projection
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (q : Fin (N + 1)) :
    (serreCechTotal R N J).d k (k + 1) ≫ serreCechComponentProjection R N J (k + 1) q =
    (∑ p : Fin (N + 1), serreCechComponentProjection R N J k p ≫
      serreCechComponentCechBlock R N J k p q) +
    (q : ℤ).negOnePow • (serreCechComponentProjection R N J k q ≫
      serreCechComponentSheafDifferential R N J k q) := by
  rw [serreCechTotal_d_eq_actual]
  simp only [serreCechComponentProjection]
  rw [← Category.assoc]
  rw [SerreCechTotalCoordinates.d_projection_finite_explicit
    ((serreCechBicomplexFunctor R N).obj J) N (serreCechBicomplex_isZero R N J) k q]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Linear.units_smul_comp,
    serreCechComponentCechBlock, Category.assoc, Iso.hom_inv_id_assoc,
    serreCechComponentIso_innerStep]

/-- Once all lower Cech coordinates vanish, the extracted differential is the signed sheaf row. -/
theorem serreCechTotal_d_projection_of_lower_zero
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (q : Fin (N + 1))
    (x : (serreCechTotal R N J).X k)
    (hx : ∀ p : Fin (N + 1), p.val < q.val →
      (serreCechComponentProjection R N J k p).hom x = 0) :
    (serreCechComponentProjection R N J (k + 1) q).hom
      (((serreCechTotal R N J).d k (k + 1)).hom x) =
    (q : ℤ).negOnePow • (serreCechComponentSheafDifferential R N J k q).hom
      ((serreCechComponentProjection R N J k q).hom x) := by
  have hsum : (∑ p : Fin (N + 1), (serreCechComponentCechBlock R N J k p q).hom
      ((serreCechComponentProjection R N J k p).hom x)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hpq : (p : ℤ) + 1 = (q : ℤ)
    · rw [hx p (by omega), map_zero]
    · rw [serreCechComponentCechBlock_eq_zero R N J k p q hpq,
        ModuleCat.hom_zero, LinearMap.zero_apply]
  have hd := congrArg (fun f : (serreCechTotal R N J).X k ⟶
      serreCechComponent R N J (k + 1) q => f.hom x)
    (serreCechTotal_d_projection R N J k q)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, hsum, zero_add] using hd

/-- The finite differential matrix is conjugation of the genuine total blocks. -/
theorem serreCechComponent_d_matrix
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p q : Fin (N + 1)) :
    serreCechComponentInclusion R N J k p ≫ (serreCechTotal R N J).d k (k + 1) ≫
      serreCechComponentProjection R N J (k + 1) q =
    (serreCechComponentIso R N J k p).inv ≫
      (SerreCechTotalCoordinates.outerStep ((serreCechBicomplexFunctor R N).obj J)
        k (p : ℤ) ≫
        SerreCechTotalCoordinates.inclusion ((serreCechBicomplexFunctor R N).obj J)
          (k + 1) ((p : ℤ) + 1) ≫
        SerreCechTotalCoordinates.projection ((serreCechBicomplexFunctor R N).obj J)
          (k + 1) (q : ℤ) +
      (p : ℤ).negOnePow •
        (SerreCechTotalCoordinates.innerStep ((serreCechBicomplexFunctor R N).obj J)
          k (p : ℤ) ≫
          SerreCechTotalCoordinates.inclusion ((serreCechBicomplexFunctor R N).obj J)
            (k + 1) (p : ℤ) ≫
          SerreCechTotalCoordinates.projection ((serreCechBicomplexFunctor R N).obj J)
            (k + 1) (q : ℤ))) ≫
      (serreCechComponentIso R N J (k + 1) q).hom := by
  rw [serreCechTotal_d_eq_actual]
  simp only [serreCechComponentInclusion, serreCechComponentProjection, Category.assoc]
  rw [← SerreCechTotalCoordinates.inclusion_d_projection]
  simp only [Category.assoc]

/-- The diagonal finite-coordinate block retains precisely the Cech-degree sign. -/
theorem serreCechComponent_d_self
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponentInclusion R N J k p ≫ (serreCechTotal R N J).d k (k + 1) ≫
      serreCechComponentProjection R N J (k + 1) p =
      (p : ℤ).negOnePow • serreCechComponentSheafDifferential R N J k p := by
  rw [serreCechTotal_d_eq_actual]
  have hblock := congrArg (fun t => (serreCechComponentIso R N J k p).inv ≫ t ≫
    (serreCechComponentIso R N J (k + 1) p).hom)
    (SerreCechTotalCoordinates.inclusion_d_projection_self
      ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ))
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul] at hblock
  simp only [serreCechComponentInclusion, serreCechComponentProjection, Category.assoc]
  rw [hblock]
  congr 1
  rw [serreCechComponentIso_innerStep, Iso.inv_hom_id_assoc]

/-- The finite differential has no blocks other than fixed or next Cech degree. -/
theorem serreCechComponent_d_eq_zero
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p q : Fin (N + 1))
    (hinner : p ≠ q) (houter : (p : ℤ) + 1 ≠ (q : ℤ)) :
    serreCechComponentInclusion R N J k p ≫ (serreCechTotal R N J).d k (k + 1) ≫
      serreCechComponentProjection R N J (k + 1) q = 0 := by
  have hinner' : (p : ℤ) ≠ (q : ℤ) := by
    intro h
    apply hinner
    apply Fin.ext
    omega
  have hblock := congrArg (fun t => (serreCechComponentIso R N J k p).inv ≫ t ≫
    (serreCechComponentIso R N J (k + 1) q).hom)
    (SerreCechTotalCoordinates.inclusion_d_projection_eq_zero
      ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ) (q : ℤ) hinner' houter)
  simpa only [serreCechComponentInclusion, serreCechComponentProjection, Category.assoc,
    comp_zero, zero_comp] using hblock

variable {J J' : CochainComplex (space R N).Modules ℤ}

/-- The original natural-degree Cech map of the original sheaf chain-map component. -/
def serreCechComponentMap (f : J ⟶ J') (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N J k p ⟶ serreCechComponent R N J' k p :=
  ((serreSheafCechFunctor R N).map (f.f (k - (p : ℤ)))).f p.val

/-- The component isomorphism carries the actual bicomplex map to that original Cech map. -/
theorem serreCechComponentIso_map (f : J ⟶ J') (k : ℤ) (p : Fin (N + 1)) :
    SerreCechTotalCoordinates.componentMap ((serreCechBicomplexFunctor R N).map f)
      k (p : ℤ) ≫ (serreCechComponentIso R N J' k p).hom =
    (serreCechComponentIso R N J k p).hom ≫ serreCechComponentMap R N f k p := by
  exact SerreCechTotalCoordinates.extendMap_f_hom
    ((serreSheafCechFunctor R N).map (f.f (k - (p : ℤ)))) p.val

/-- Extracting an actual total map gives the original Cech map in each sheaf column. -/
@[reassoc]
theorem serreCechTotalMap_projection (f : J ⟶ J') (k : ℤ) (p : Fin (N + 1)) :
    (serreCechTotalMap R N f).f k ≫ serreCechComponentProjection R N J' k p =
      serreCechComponentProjection R N J k p ≫ serreCechComponentMap R N f k p := by
  simp only [serreCechComponentProjection]
  rw [← Category.assoc]
  rw [show (serreCechTotalMap R N f).f k =
    (HomologicalComplex₂.total.map ((serreCechBicomplexFunctor R N).map f)
      (ComplexShape.up ℤ)).f k from rfl]
  rw [SerreCechTotalCoordinates.totalMap_projection, Category.assoc,
    serreCechComponentIso_map]
  simp only [Category.assoc]


end ArithCoh.SerreLambda
