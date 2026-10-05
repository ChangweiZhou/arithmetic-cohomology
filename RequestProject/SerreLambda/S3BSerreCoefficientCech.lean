module

public import RequestProject.SerreLambda.S3BSerreFiniteModel
public import RequestProject.TwistGeneration.ProjectiveCoefficientSheaf
public import RequestProject.PNSerreDuality.ConcentratedTerms
public import RequestProject.ClosedImmersion.PushforwardSections
public import RequestProject.NumberField.Codifferent
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
The coefficient comparison on the original finite standard projective cover.
Every component uses the genuine finite-projective section tensor equivalence,
transported through the actual pushforward base action. The differentials are
the existing sheaf Cech differentials. Translation is extension along q ↦ c+q,
with no formal-shift sign and no replacement of the geometric coefficient sheaf.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechSys ArithCoh.PNSerre
open ArithCoh.PNCoh ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.TwistGeneration NumberField

namespace ArithCoh.SerreLambda

namespace SerreCoefficientCechAux

variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
  (P : Type) [AddCommGroup P] [Module R P] (S T : System ι R)
  (e : ∀ I, P ⊗[R] S.M I ≃ₗ[R] T.M I)

/-- Finite products in the actual concentration coordinates commute with tensor. -/
def concentratedTensorEquiv (n : ℕ) :
    P ⊗[R] concentratedCochains S n ≃ₗ[R] concentratedCochains T n := by
  classical
  exact ((concentratedCochainsEquiv S n).lTensor P).trans
    ((TensorProduct.piRight R R P
      (fun I : {I : Finset ι // I.card = n} => S.M I.val)).trans
      ((LinearEquiv.piCongrRight
        (fun I : {I : Finset ι // I.card = n} => e I.val)).trans
        (concentratedCochainsEquiv T n).symm))

/-- The finite product comparison has the actual sectionwise pure-tensor formula. -/
theorem concentratedTensorEquiv_tmul (n : ℕ) (p : P)
    (z : concentratedCochains S n) (I : {I : Finset ι // I.card = n}) :
    concentratedCochainsEquiv T n (concentratedTensorEquiv P S T e n (p ⊗ₜ[R] z)) I =
      e I.val (p ⊗ₜ[R] z.val I.val) := by
  simp only [concentratedTensorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul] <;> rfl

end SerreCoefficientCechAux

section CurveCoefficients

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (G : C.X.Modules)
  (P : Type) [AddCommGroup P] [Module (𝓞 K) P]

/-- The specified embedding and structure map give the original curve base action. -/
theorem curveCoefficient_baseHom :
    C.embedding.appTop.hom.comp (pnBase (𝓞 K) C.dimension) = baseHom C.f := by
  rw [← ArithCoh.ClosedImmersion.baseHom_comp]
  exact congrArg baseHom C.overBase

/-- Actual direct-image sections, with their ambient action identified with the
original curve action. The underlying section map is literally the identity. -/
def curveCoefficientSectionsOver (U : (space (𝓞 K) C.dimension).Opens) :
    RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U ≃ₗ[𝓞 K]
    RSec (baseAction (baseHom C.f) G) (C.embedding ⁻¹ᵁ U) where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    simpa only [ArithCoh.ClosedImmersion.sectionsEquiv_apply,
      ArithCoh.ClosedImmersion.baseSec_preimage, curveCoefficient_baseHom] using
      ArithCoh.ClosedImmersion.sectionsEquiv_smul C.embedding G U
        (baseSec (pnBase (𝓞 K) C.dimension) U r) s

@[simp] theorem curveCoefficientSectionsOver_apply
    (U : (space (𝓞 K) C.dimension).Opens)
    (s : RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U) :
    curveCoefficientSectionsOver C G U s = s := rfl

/-- The scalar reconciliation respects the original restrictions on preimages. -/
theorem curveCoefficientSectionsOver_restrict
    {U V : (space (𝓞 K) C.dimension).Opens} (h : V ≤ U)
    (s : RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U) :
    curveCoefficientSectionsOver C G V
      (rres (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj G)) h s) =
    rres (baseAction (baseHom C.f) G)
      ((Opens.map C.embedding.base).map (homOfLE h)).le
      (curveCoefficientSectionsOver C G U s) := rfl

/-- The original ambient Cech complex of the genuine curve sheaf. -/
abbrev curveCoefficientSourceCech : CochainComplex (ModuleCat (𝓞 K)) ℕ :=
  sheafCechComplex (baseAction (pnBase (𝓞 K) C.dimension)
    ((Scheme.Modules.pushforward C.embedding).obj G)) (pnSys (𝓞 K) C.dimension)

/-- Cech of the pushforward of the independent geometric coefficient sheaf. -/
abbrev curveCoefficientTargetCech : CochainComplex (ModuleCat (𝓞 K)) ℕ :=
  curveCoefficientSourceCech C (projectiveCoefficient (baseHom C.f) G P)

/-- The existing Cech map of the actual sheaf morphism s ↦ p ⊗ s. -/
def curveCoefficientTensorWithCech (p : P) :
    curveCoefficientSourceCech C G ⟶ curveCoefficientTargetCech C G P :=
  (serreSheafCechFunctor (𝓞 K) C.dimension).map
    ((Scheme.Modules.pushforward C.embedding).map
      (projectiveCoefficientTensorWith (baseHom C.f) G P p))

variable [Module.Finite (𝓞 K) P] [Module.Projective (𝓞 K) P]

/-- Tensor on actual direct-image sections, via the original curve base action. -/
def curveCoefficientTensorSections (U : (space (𝓞 K) C.dimension).Opens) :
    P ⊗[𝓞 K] RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U ≃ₗ[𝓞 K]
    RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (projectiveCoefficient (baseHom C.f) G P))) U :=
  ((curveCoefficientSectionsOver C G U).lTensor P).trans
    ((projectiveCoefficientTensorSections (baseHom C.f) G P (C.embedding ⁻¹ᵁ U)).trans
      (curveCoefficientSectionsOver C (projectiveCoefficient (baseHom C.f) G P) U).symm)

/-- On pure tensors the map is the actual pushed-forward tensorWith morphism. -/
theorem curveCoefficientTensorSections_tmul
    (U : (space (𝓞 K) C.dimension).Opens) (p : P)
    (s : RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U) :
    curveCoefficientTensorSections C G P U (p ⊗ₜ[𝓞 K] s) =
      (((Scheme.Modules.pushforward C.embedding).map
        (projectiveCoefficientTensorWith (baseHom C.f) G P p)).app U s) := rfl

/-- Naturality is for the original direct-image restrictions, before passing to
cochains or cohomology. -/
theorem curveCoefficientTensorSections_restrict
    {U V : (space (𝓞 K) C.dimension).Opens} (h : V ≤ U)
    (t : P ⊗[𝓞 K] RSec (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) U) :
    rres (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (projectiveCoefficient (baseHom C.f) G P))) h
      (curveCoefficientTensorSections C G P U t) =
    curveCoefficientTensorSections C G P V
      ((rres (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj G)) h).lTensor P t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p s =>
    change rres (baseAction (baseHom C.f) (projectiveCoefficient (baseHom C.f) G P))
        ((Opens.map C.embedding.base).map (homOfLE h)).le
        (projectiveCoefficientTensorSections (baseHom C.f) G P (C.embedding ⁻¹ᵁ U)
          (p ⊗ₜ[𝓞 K] curveCoefficientSectionsOver C G U s)) =
      projectiveCoefficientTensorSections (baseHom C.f) G P (C.embedding ⁻¹ᵁ V)
        (p ⊗ₜ[𝓞 K] rres (baseAction (baseHom C.f) G)
          ((Opens.map C.embedding.base).map (homOfLE h)).le
          (curveCoefficientSectionsOver C G U s))
    simpa only [LinearMap.lTensor_tmul] using
      projectiveCoefficientTensorSections_restrict (baseHom C.f) G P
        ((Opens.map C.embedding.base).map (homOfLE h)).le
        (p ⊗ₜ[𝓞 K] curveCoefficientSectionsOver C G U s)
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The finite concentration coordinates allow tensor to pass through precisely
the original family of (q+1)-fold projective intersections. -/
def curveCoefficientCechTermEquiv (q : ℕ) :
    P ⊗[𝓞 K] (curveCoefficientSourceCech C G).X q ≃ₗ[𝓞 K]
      (curveCoefficientTargetCech C G P).X q := by
  classical
  let S : System (Fin (C.dimension + 1)) (𝓞 K) :=
    baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) (pnSys (𝓞 K) C.dimension)
  let T : System (Fin (C.dimension + 1)) (𝓞 K) :=
    baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (projectiveCoefficient (baseHom C.f) G P))) (pnSys (𝓞 K) C.dimension)
  let e : ∀ I : Finset (Fin (C.dimension + 1)), P ⊗[𝓞 K] S.M I ≃ₗ[𝓞 K] T.M I :=
    fun I => curveCoefficientTensorSections C G P ((pnSys (𝓞 K) C.dimension).O I)
  exact SerreCoefficientCechAux.concentratedTensorEquiv P S T e (q + 1)

/-- The term equivalence is the original sheaf-Cech map on each pure tensor. -/
theorem curveCoefficientCechTermEquiv_tmul (q : ℕ) (p : P)
    (z : (curveCoefficientSourceCech C G).X q) :
    curveCoefficientCechTermEquiv C G P q (p ⊗ₜ[𝓞 K] z) =
      (curveCoefficientTensorWithCech C G P p).f q z := by
  let S : System (Fin (C.dimension + 1)) (𝓞 K) :=
    baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj G)) (pnSys (𝓞 K) C.dimension)
  let T : System (Fin (C.dimension + 1)) (𝓞 K) :=
    baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (projectiveCoefficient (baseHom C.f) G P))) (pnSys (𝓞 K) C.dimension)
  let e : ∀ I : Finset (Fin (C.dimension + 1)), P ⊗[𝓞 K] S.M I ≃ₗ[𝓞 K] T.M I :=
    fun I => curveCoefficientTensorSections C G P ((pnSys (𝓞 K) C.dimension).O I)
  apply (concentratedCochainsEquiv T (q + 1)).injective
  funext I
  exact (SerreCoefficientCechAux.concentratedTensorEquiv_tmul P S T e
    (q + 1) p z I).trans (by rfl)

/-- A genuine chain isomorphism; its chain equation is the chain equation of the
actual tensorWith sheaf map, extended from pure tensors by tensor extensionality. -/
def curveCoefficientCechTensorIso :
    ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) P)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (curveCoefficientSourceCech C G) ≅
    curveCoefficientTargetCech C G P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (curveCoefficientCechTermEquiv C G P q).toModuleIso) (by
      intro q q' hqq'
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro p z
      change (curveCoefficientTargetCech C G P).d q q'
          (curveCoefficientCechTermEquiv C G P q (p ⊗ₜ[𝓞 K] z)) =
        curveCoefficientCechTermEquiv C G P q'
          (p ⊗ₜ[𝓞 K] (curveCoefficientSourceCech C G).d q q' z)
      rw [curveCoefficientCechTermEquiv_tmul, curveCoefficientCechTermEquiv_tmul]
      exact congrArg (fun f => f z) ((curveCoefficientTensorWithCech C G P p).comm q q'))

/-- Component formula in the original section coordinates, with the scalar action
on the right being the curve's original baseHom C.f action. -/
theorem curveCoefficientCechTensorIso_tmul_component (q : ℕ) (p : P)
    (z : (curveCoefficientSourceCech C G).X q)
    (I : Finset (Fin (C.dimension + 1))) (l : Module.Dual (𝓞 K) P) :
    (((curveCoefficientCechTensorIso C G P).hom.f q (p ⊗ₜ[𝓞 K] z)).val I).val l =
      (l p) • curveCoefficientSectionsOver C G ((pnSys (𝓞 K) C.dimension).O I)
        (z.val I) := by
  change ((curveCoefficientCechTermEquiv C G P q (p ⊗ₜ[𝓞 K] z)).val I).val l = _
  rw [curveCoefficientCechTermEquiv_tmul]
  rfl

end CurveCoefficients

namespace SerreCoefficientCechAux

variable {R : Type} [CommRing R] (P : Type) [AddCommGroup P] [Module R P]
  (A B : CochainComplex (ModuleCat R) ℕ) (c : ℤ)

/-- Restricting tensor of the original translated complex gives tensor of the
original natural-degree complex, with the original extension identifications. -/
def tensorTranslatedRestrictionIso :
    (((MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (A.extend (ComplexShape.embeddingUpIntGE c))).restriction
        (ComplexShape.embeddingUpIntGE c) ≅
    ((MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapIso
      (A.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl)) (by
        intro i j hij
        change (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map
            (A.extendXIso (ComplexShape.embeddingUpIntGE c) (i := i) rfl).hom ≫
            (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map (A.d i j) =
          (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map
            ((A.extend (ComplexShape.embeddingUpIntGE c)).d
              (c + (i : ℤ)) (c + (j : ℤ))) ≫
            (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map
              (A.extendXIso (ComplexShape.embeddingUpIntGE c) (i := j) rfl).hom
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [A.extend_d_eq (ComplexShape.embeddingUpIntGE c)
          (show (ComplexShape.embeddingUpIntGE c).f i = c + (i : ℤ) from rfl)
          (show (ComplexShape.embeddingUpIntGE c).f j = c + (j : ℤ) from rfl)]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Tensor preserves the actual zero terms below the translated lower endpoint. -/
theorem tensorTranslated_isZero (k : ℤ) (hk : k < c) :
    IsZero ((((MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (A.extend (ComplexShape.embeddingUpIntGE c))).X k) :=
  (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map_isZero
    (A.isZero_extend_X (ComplexShape.embeddingUpIntGE c) k (by
      intro q
      change c + (q : ℤ) ≠ k
      omega))

variable (e : ((MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapHomologicalComplex
  (ComplexShape.up ℕ)).obj A ≅ B)

/-- Translation of an actual coefficient chain isomorphism. Its differential is
still the original differential, and its source is tensor of the translated complex. -/
def tensorTranslatedIso :
    ((MonoidalCategory.tensorLeft (ModuleCat.of R P)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (A.extend (ComplexShape.embeddingUpIntGE c)) ≅
    B.extend (ComplexShape.embeddingUpIntGE c) :=
  SerreCechSingleAux.restrictionIsoExtend c _ B
    (tensorTranslated_isZero P A c)
    (tensorTranslatedRestrictionIso P A c ≪≫ e)

/-- The translated comparison in degree c+q, normalized by the actual extension
identifications on both sides. -/
theorem tensorTranslatedIso_hom_f (q : ℕ) :
    (tensorTranslatedIso P A B c e).hom.f (c + (q : ℤ)) ≫
        (B.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).hom =
      (MonoidalCategory.tensorLeft (ModuleCat.of R P)).map
          (A.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).hom ≫
        e.hom.f q := by
  rw [tensorTranslatedIso, SerreCechSingleAux.restrictionIsoExtend_hom_f]
  change (𝟙 _ ≫ ((MonoidalCategory.tensorLeft (ModuleCat.of R P)).map
      (A.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).hom ≫ e.hom.f q) ≫
      (B.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv) ≫
      (B.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).hom = _
  simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SerreCoefficientCechAux

section ArithmeticSerreCoefficients

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The independently defined geometric target with the actual codifferent. -/
def arithmeticSerreCoefficientTarget : C.X.Modules :=
  projectiveCoefficient (baseHom C.f) (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K))

/-- The original translated Cech complex of this geometric coefficient sheaf. -/
def arithmeticSerreCoefficientTranslatedCech : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  (curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
    (arithmeticSerreCoefficientTarget C L hL)).extend
      (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))

/-- The requested actual chain isomorphism D ⊗ Cech(i_*G) ≅ Cech(i_*(D ⊗ G)). -/
def arithmeticSerreCoefficientCechIso :
    ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTarget C L hL)) ≅
    curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
      (arithmeticSerreCoefficientTarget C L hL) :=
  curveCoefficientCechTensorIso C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K))

/-- The coefficient comparison after the literal q ↦ c+q translation. -/
def arithmeticSerreCoefficientTranslatedCechIso :
    ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (arithmeticSerreTranslatedCech C L hL) ≅
    arithmeticSerreCoefficientTranslatedCech C L hL :=
  SerreCoefficientCechAux.tensorTranslatedIso (Dinv ℤ (𝓞 K)) _ _
    (C.codimension : ℤ) (arithmeticSerreCoefficientCechIso C L hL)

/-- The actual finite-model comparison into the geometric coefficient Cech target. -/
def arithmeticSerreCoefficientModelToCech :
    ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (arithmeticSerreTranslatedModel C L hL) ⟶
    arithmeticSerreCoefficientTranslatedCech C L hL :=
  ((MonoidalCategory.tensorLeft (ModuleCat.of (𝓞 K) (Dinv ℤ (𝓞 K)))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (arithmeticSerreTranslatedModelToCech C L hL) ≫
      (arithmeticSerreCoefficientTranslatedCechIso C L hL).hom

/-- Pure tensors after translation, expressed using the original curve sheaf map. -/
theorem arithmeticSerreCoefficientTranslatedCechIso_tmul (q : ℕ)
    (η : Dinv ℤ (𝓞 K))
    (z : (arithmeticSerreTranslatedCech C L hL).X ((C.codimension : ℤ) + q)) :
    ((curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
        (arithmeticSerreCoefficientTarget C L hL)).extendXIso
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) (i := q) rfl).hom
      ((arithmeticSerreCoefficientTranslatedCechIso C L hL).hom.f
        ((C.codimension : ℤ) + q) (η ⊗ₜ[𝓞 K] z)) =
    (curveCoefficientTensorWithCech C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K)) η).f q
      (((curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTarget C L hL)).extendXIso
          (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) (i := q) rfl).hom z) := by
  have h := congrArg (fun f => f (η ⊗ₜ[𝓞 K] z))
    (SerreCoefficientCechAux.tensorTranslatedIso_hom_f (Dinv ℤ (𝓞 K)) _ _
      (C.codimension : ℤ) (arithmeticSerreCoefficientCechIso C L hL) q)
  change _ = curveCoefficientCechTermEquiv C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K)) q
      (η ⊗ₜ[𝓞 K] _) at h
  exact h.trans (curveCoefficientCechTermEquiv_tmul C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K)) q η _)

/-- The same formula after tensoring the specific original finite-model map. -/
theorem arithmeticSerreCoefficientModelToCech_tmul (q : ℕ) (η : Dinv ℤ (𝓞 K))
    (z : (arithmeticSerreTranslatedModel C L hL).X ((C.codimension : ℤ) + q)) :
    ((curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
        (arithmeticSerreCoefficientTarget C L hL)).extendXIso
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) (i := q) rfl).hom
      ((arithmeticSerreCoefficientModelToCech C L hL).f
        ((C.codimension : ℤ) + q) (η ⊗ₜ[𝓞 K] z)) =
    (curveCoefficientTensorWithCech C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL) (Dinv ℤ (𝓞 K)) η).f q
      (((curveCoefficientSourceCech C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTarget C L hL)).extendXIso
          (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) (i := q) rfl).hom
        ((arithmeticSerreTranslatedModelToCech C L hL).f
          ((C.codimension : ℤ) + q) z)) :=
  arithmeticSerreCoefficientTranslatedCechIso_tmul C L hL q η
    ((arithmeticSerreTranslatedModelToCech C L hL).f ((C.codimension : ℤ) + q) z)

end ArithmeticSerreCoefficients
end ArithCoh.SerreLambda
