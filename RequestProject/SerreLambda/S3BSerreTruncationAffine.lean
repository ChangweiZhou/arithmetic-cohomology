module

public import RequestProject.SerreLambda.S3BSerreTruncationKernel
public import RequestProject.SerreLambda.S3BSerreTruncationEvaluation
public import RequestProject.SerreLambda.S3BSerreTruncation
public import RequestProject.SerreLambda.S3BSerreAffineHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Both exact arrows of the canonical S3B smart-truncation span are
quasi-isomorphisms after evaluation on every affine ambient open and every
nonempty standard intersection. Typed kernel and homology-projection lemmas
are proved before substituting the actual S3B sheaves. The final declarations
retain the original geometric Serre projection, including codimension zero. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace ArithCoh.SerreLambda

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- A map from a short complex with zero outgoing differential is a
quasi-isomorphism when its middle map is the actual target kernel and its
incoming component is epi. -/
theorem serreShortComplex_quasiIso_of_middleKernel
    {S₁ S₂ : ShortComplex B} (φ : S₁ ⟶ S₂) (hg : S₁.g = 0)
    (w : φ.τ₂ ≫ S₂.g = 0) (hw : IsLimit (KernelFork.ofι φ.τ₂ w))
    [Epi φ.τ₁] : ShortComplex.QuasiIso φ := by
  let e := S₂.isoCyclesOfIsLimit hw
  have he : ShortComplex.cyclesMap φ = S₁.iCycles ≫ e.hom := by
    apply (cancel_mono S₂.iCycles).mp
    simp only [ShortComplex.cyclesMap_i, Category.assoc,
      ShortComplex.isoCyclesOfIsLimit_hom_iCycles, e, KernelFork.ι_ofι]
  haveI := S₁.isIso_iCycles hg
  haveI : IsIso (ShortComplex.cyclesMap φ) := by rw [he]; infer_instance
  rw [ShortComplex.quasiIso_iff]
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi inferInstance inferInstance

/-- The actual boundary component of the canonical inclusion is a kernel
of the outgoing differential of the original integer complex. -/
def serreTruncLETopIsKernel (K : CochainComplex A ℤ) (n : ℤ) :
    IsLimit (KernelFork.ofι ((CochainComplex.ιTruncLE K n).f n)
      (show (CochainComplex.ιTruncLE K n).f n ≫ K.d n (n + 1) = 0 from by
        rw [(CochainComplex.ιTruncLE K n).comm]
        have hz := CochainComplex.isZero_of_isStrictlyLE
          (CochainComplex.truncLE K n) n (n + 1) (by omega)
        rw [hz.eq_of_tgt ((CochainComplex.truncLE K n).d n (n + 1)) 0, zero_comp])) := by
  let e := K.truncLEXIsoCycles (ComplexShape.embeddingUpIntLE n)
    (i := 0) (i' := n) (by simp)
    ((ComplexShape.boundaryLE_embeddingUpIntLE_iff n 0).mpr rfl)
  refine IsLimit.ofIsoLimit (K.cyclesIsKernel (i := n) (j := n + 1)
    (CochainComplex.next ℤ n)) (Fork.ext e.symm ?_)
  change e.inv ≫ (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE n)).f n =
    K.iCycles n
  rw [← serreTruncLECycles_inclusion K (ComplexShape.embeddingUpIntLE n)
    (j := 0) (j' := n) (by simp) ((ComplexShape.boundaryLE_embeddingUpIntLE_iff n 0).mpr rfl)]
  simp only [e, Iso.inv_hom_id_assoc]

/-- The canonical homology class map from a term whose outgoing
differential vanishes. -/
def serreCochainTopClass (T : CochainComplex B ℤ) (n : ℤ)
    (hg : T.d n (n + 1) = 0) : T.X n ⟶ T.homology n :=
  (T.iCyclesIso n (n + 1) (CochainComplex.next ℤ n) hg).inv ≫ T.homologyπ n

theorem serreCochainTopClass_epi (T : CochainComplex B ℤ) (n : ℤ)
    (hg : T.d n (n + 1) = 0) : Epi (serreCochainTopClass T n hg) := by
  dsimp only [serreCochainTopClass]
  infer_instance

theorem serreCochainTopClass_isIso (T : CochainComplex B ℤ) (n : ℤ)
    (hg : T.d n (n + 1) = 0) (hf : T.d (n - 1) n = 0) :
    IsIso (serreCochainTopClass T n hg) := by
  haveI := T.isIso_homologyπ (n - 1) n (CochainComplex.prev ℤ n) hf
  dsimp only [serreCochainTopClass]
  infer_instance

/-- The canonical class map retains any literal factorization of a chain
map's top component through closed representatives. -/
theorem serreCochainTopClass_homologyMap_factor
    {T J : CochainComplex B ℤ} (a : T ⟶ J) (n : ℤ)
    (hg : T.d n (n + 1) = 0) {W : B} (u : T.X n ⟶ W)
    (k : W ⟶ J.X n) (j : ℤ) (hj : (ComplexShape.up ℤ).next n = j)
    (hk : k ≫ J.d n j = 0) (ha : a.f n = u ≫ k) :
    serreCochainTopClass T n hg ≫ homologyMap a n =
      u ≫ J.liftCycles k j hj hk ≫ J.homologyπ n := by
  have hc : (T.iCyclesIso n (n + 1) (CochainComplex.next ℤ n) hg).inv ≫
      cyclesMap a n = u ≫ J.liftCycles k j hj hk := by
    apply (cancel_mono (J.iCycles n)).mp
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.iCyclesIso_inv_hom_id_assoc,
      HomologicalComplex.liftCycles_i, ha]
  dsimp only [serreCochainTopClass]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, hc, Category.assoc]

/-- When both outgoing differentials vanish, the canonical top class
maps are natural under the actual chain map. -/
theorem serreCochainTopClass_naturality
    {T S : CochainComplex B ℤ} (b : T ⟶ S) (n : ℤ)
    (hT : T.d n (n + 1) = 0) (hS : S.d n (n + 1) = 0) :
    serreCochainTopClass T n hT ≫ homologyMap b n =
      b.f n ≫ serreCochainTopClass S n hS := by
  have hc : (T.iCyclesIso n (n + 1) (CochainComplex.next ℤ n) hT).inv ≫
      cyclesMap b n = b.f n ≫
        (S.iCyclesIso n (n + 1) (CochainComplex.next ℤ n) hS).inv := by
    apply (cancel_mono (S.iCycles n)).mp
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.iCyclesIso_inv_hom_id_assoc,
      HomologicalComplex.iCyclesIso_inv_hom_id, Category.comp_id]
  dsimp only [serreCochainTopClass]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, hc, Category.assoc]

variable (F : A ⥤ B) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    (D : CochainComplex A ℕ) (q : ℕ)

/-- Below the boundary, evaluation of the canonical inclusion is a
quasi-isomorphism by its actual isomorphism and monomorphism components. -/
theorem serreMappedTruncationι_quasiIsoAt_lt (i : ℤ) (hi : i < (q : ℤ)) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map (serreNatTruncationι D q)) i := by
  let a := serreNatTruncationι D q
  let φ := (shortComplexFunctor' B (.up ℤ) (i - 1) i (i + 1)).map
    ((F.mapHomologicalComplex (.up ℤ)).map a)
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (CochainComplex.prev ℤ i)
    (CochainComplex.next ℤ i)]
  haveI : IsIso φ.τ₁ := by
    change IsIso (F.map (a.f (i - 1)))
    haveI := serreNatTruncationι_isIso_f D q (i - 1) (by omega)
    infer_instance
  haveI : IsIso φ.τ₂ := by
    change IsIso (F.map (a.f i))
    haveI := serreNatTruncationι_isIso_f D q i hi
    infer_instance
  haveI : Mono φ.τ₃ := by
    change Mono (F.map (a.f (i + 1)))
    haveI : Mono (a.f (i + 1)) := by
      dsimp only [a, serreNatTruncationι, CochainComplex.ιTruncLE]
      infer_instance
    infer_instance
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- At the boundary, evaluation preserves the actual kernel fork of the
canonical inclusion; its incoming component is an isomorphism. -/
theorem serreMappedTruncationι_quasiIsoAt_top :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map (serreNatTruncationι D q)) (q : ℤ) := by
  let DZ := D.extend ComplexShape.embeddingUpNat
  let T := serreNatTruncation D q
  let a := serreNatTruncationι D q
  let φ := (shortComplexFunctor' B (.up ℤ) ((q : ℤ) - 1) (q : ℤ) ((q : ℤ) + 1)).map
    ((F.mapHomologicalComplex (.up ℤ)).map a)
  rw [quasiIsoAt_iff' _ ((q : ℤ) - 1) (q : ℤ) ((q : ℤ) + 1)
    (CochainComplex.prev ℤ (q : ℤ)) (CochainComplex.next ℤ (q : ℤ))]
  haveI : IsIso φ.τ₁ := by
    change IsIso (F.map (a.f ((q : ℤ) - 1)))
    haveI := serreNatTruncationι_isIso_f D q ((q : ℤ) - 1) (by omega)
    infer_instance
  have hz := CochainComplex.isZero_of_isStrictlyLE
    (CochainComplex.truncLE DZ (q : ℤ)) (q : ℤ) ((q : ℤ) + 1) (by omega)
  have hg : (((F.mapHomologicalComplex (.up ℤ)).obj T).sc'
      ((q : ℤ) - 1) (q : ℤ) ((q : ℤ) + 1)).g = 0 := by
    change F.map (T.d (q : ℤ) ((q : ℤ) + 1)) = 0
    rw [hz.eq_of_tgt (T.d (q : ℤ) ((q : ℤ) + 1)) 0, F.map_zero]
  have w : a.f (q : ℤ) ≫ DZ.d (q : ℤ) ((q : ℤ) + 1) = 0 := by
    rw [a.comm, hz.eq_of_tgt (T.d (q : ℤ) ((q : ℤ) + 1)) 0, zero_comp]
  have hw : IsLimit (KernelFork.ofι (a.f (q : ℤ)) w) := serreTruncLETopIsKernel DZ (q : ℤ)
  have wm : F.map (a.f (q : ℤ)) ≫ F.map (DZ.d (q : ℤ) ((q : ℤ) + 1)) = 0 := by
    rw [← F.map_comp, w, F.map_zero]
  have hwm : IsLimit (KernelFork.ofι (F.map (a.f (q : ℤ))) wm) := by
    have h := KernelFork.mapIsLimit (KernelFork.ofι (a.f (q : ℤ)) w) hw F
    simpa only [KernelFork.map, KernelFork.ι_ofι] using h
  exact serreShortComplex_quasiIso_of_middleKernel φ hg wm hwm

/-- For the exact canonical left arrow, kernel preservation and the
actual evaluated original complex's upper exactness suffice. -/
theorem serreMappedTruncationι_quasiIso
    (hoff : ∀ i : ℤ, (q : ℤ) < i →
      ((F.mapHomologicalComplex (.up ℤ)).obj (D.extend ComplexShape.embeddingUpNat)).ExactAt i) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (serreNatTruncationι D q)) := by
  rw [quasiIso_iff]
  intro i
  rcases lt_trichotomy i (q : ℤ) with hi | hi | hi
  · exact serreMappedTruncationι_quasiIsoAt_lt F D q i hi
  · subst i
    exact serreMappedTruncationι_quasiIsoAt_top F D q
  · have hz := CochainComplex.isZero_of_isStrictlyLE
      (CochainComplex.truncLE (D.extend ComplexShape.embeddingUpNat) (q : ℤ))
        (q : ℤ) i hi
    have ht : ((F.mapHomologicalComplex (.up ℤ)).obj (serreNatTruncation D q)).ExactAt i :=
      ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero hz)
    exact (quasiIsoAt_iff_exactAt _ i ht).mpr (hoff i hi)

/-- The evaluated actual right arrow is a quasi-isomorphism whenever the
given original evaluated homology isomorphism has the prescribed literal
cycle projection. The proof compares these very maps after the canonical
epimorphic top class map. -/
theorem serreMappedTruncationToSingle_quasiIso
    (d : D.X q ⟶ D.X (q + 1)) (hd : D.d q (q + 1) = d)
    (wd : D.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    {H : A} (π : kernel d ⟶ H)
    (wπ : kernel.lift d (D.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (eH : (serreMapNatComplex F D).homology q ≅ F.obj H)
    (hπ : (serreMapNatComplex F D).liftCycles (F.map (kernel.ι d)) (q + 1)
      (CochainComplex.next ℕ q)
      (serreMapNatCycle_closed F D q (kernel.ι d) (by rw [hd]; exact kernel.condition d)) ≫
        (serreMapNatComplex F D).homologyπ q ≫ eH.hom = F.map π)
    (hoff : ∀ i : ℤ, i ≠ (q : ℤ) → (serreMapExtendedComplex F D).ExactAt i) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
      (serreNatTruncationToSingle D q d hd wd π wπ)) := by
  let T := (F.mapHomologicalComplex (.up ℤ)).obj (serreNatTruncation D q)
  let S := (F.mapHomologicalComplex (.up ℤ)).obj ((single A (.up ℤ) (q : ℤ)).obj H)
  let a := (F.mapHomologicalComplex (.up ℤ)).map (serreNatTruncationι D q)
  let b := (F.mapHomologicalComplex (.up ℤ)).map
    (serreNatTruncationToSingle D q d hd wd π wπ)
  let u := F.map (serreNatTruncationCycles D q d hd)
  haveI : QuasiIso a := serreMappedTruncationι_quasiIso F D q
    (fun i hi => hoff i (by omega))
  have hgT : T.d (q : ℤ) ((q : ℤ) + 1) = 0 := by
    have hz := CochainComplex.isZero_of_isStrictlyLE
      (CochainComplex.truncLE (D.extend ComplexShape.embeddingUpNat) (q : ℤ))
        (q : ℤ) ((q : ℤ) + 1) (by omega)
    change F.map ((serreNatTruncation D q).d (q : ℤ) ((q : ℤ) + 1)) = 0
    rw [hz.eq_of_tgt ((serreNatTruncation D q).d (q : ℤ) ((q : ℤ) + 1)) 0,
      F.map_zero]
  have hgS : S.d (q : ℤ) ((q : ℤ) + 1) = 0 := by
    change F.map (((single A (.up ℤ) (q : ℤ)).obj H).d (q : ℤ) ((q : ℤ) + 1)) = 0
    rw [single_obj_d, F.map_zero]
  have hfS : S.d ((q : ℤ) - 1) (q : ℤ) = 0 := by
    change F.map (((single A (.up ℤ) (q : ℤ)).obj H).d ((q : ℤ) - 1) (q : ℤ)) = 0
    rw [single_obj_d, F.map_zero]
  haveI := serreCochainTopClass_epi T (q : ℤ) hgT
  haveI := serreCochainTopClass_isIso S (q : ℤ) hgS hfS
  let eT : T.homology (q : ℤ) ≅ F.obj H :=
    asIso (homologyMap a (q : ℤ)) ≪≫ serreMapExtendHomologyIso F D q ≪≫ eH
  let eS : S.homology (q : ℤ) ≅ F.obj H :=
    (asIso (serreCochainTopClass S (q : ℤ) hgS)).symm ≪≫
      F.mapIso (singleObjXSelf (.up ℤ) (q : ℤ) H)
  have hk : kernel.ι d ≫ D.d q (q + 1) = 0 := by rw [hd]; exact kernel.condition d
  have ha : a.f (q : ℤ) = u ≫
      F.map (kernel.ι d ≫ (D.extendXIso ComplexShape.embeddingUpNat
        (i := q) (i' := (q : ℤ)) rfl).inv) := by
    change F.map ((serreNatTruncationι D q).f (q : ℤ)) =
      F.map (serreNatTruncationCycles D q d hd) ≫ F.map _
    rw [← F.map_comp]
    apply F.congr_map
    rw [← Category.assoc, serreNatTruncationCycles_ι]
    simp only [serreNatTruncationTop, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc : serreCochainTopClass T (q : ℤ) hgT ≫ homologyMap a (q : ℤ) =
      u ≫ serreMapExtendedCycleClass F D q (kernel.ι d) hk :=
    serreCochainTopClass_homologyMap_factor a (q : ℤ) hgT u
      (F.map (kernel.ι d ≫ (D.extendXIso ComplexShape.embeddingUpNat
        (i := q) (i' := (q : ℤ)) rfl).inv)) ((q + 1 : ℕ) : ℤ) (by simp)
      (serreMapExtendedCycle_closed F D q (kernel.ι d) hk) ha
  have hA : serreCochainTopClass T (q : ℤ) hgT ≫ eT.hom = u ≫ F.map π := by
    calc
      serreCochainTopClass T (q : ℤ) hgT ≫ eT.hom =
          (serreCochainTopClass T (q : ℤ) hgT ≫ homologyMap a (q : ℤ)) ≫
            (serreMapExtendHomologyIso F D q).hom ≫ eH.hom := by
        simp only [eT, Iso.trans_hom, asIso_hom, Category.assoc]
      _ = (u ≫ serreMapExtendedCycleClass F D q (kernel.ι d) hk) ≫
          (serreMapExtendHomologyIso F D q).hom ≫ eH.hom := by rw [hc]
      _ = u ≫ F.map π := by
        simp only [Category.assoc, serreMapExtendHomologyIso_literal_projection_assoc, hπ]
  have hb : b.f (q : ℤ) ≫ (F.mapIso (singleObjXSelf (.up ℤ) (q : ℤ) H)).hom =
      u ≫ F.map π := by
    change F.map ((serreNatTruncationToSingle D q d hd wd π wπ).f (q : ℤ)) ≫
      F.map (singleObjXSelf (.up ℤ) (q : ℤ) H).hom =
        F.map (serreNatTruncationCycles D q d hd) ≫ F.map π
    rw [← F.map_comp, serreNatTruncationToSingle_f_top, F.map_comp]
  have hB : serreCochainTopClass T (q : ℤ) hgT ≫ homologyMap b (q : ℤ) ≫ eS.hom =
      u ≫ F.map π := by
    rw [← Category.assoc, serreCochainTopClass_naturality b (q : ℤ) hgT hgS]
    change (b.f (q : ℤ) ≫ serreCochainTopClass S (q : ℤ) hgS) ≫ eS.hom = u ≫ F.map π
    have hcancel : serreCochainTopClass S (q : ℤ) hgS ≫ eS.hom =
        (F.mapIso (singleObjXSelf (.up ℤ) (q : ℤ) H)).hom := by
      dsimp only [eS, Iso.trans_hom, Iso.symm_hom]
      exact (asIso (serreCochainTopClass S (q : ℤ) hgS)).hom_inv_id_assoc _
    rw [Category.assoc, hcancel]
    exact hb
  have he : homologyMap b (q : ℤ) ≫ eS.hom = eT.hom :=
    (cancel_epi (serreCochainTopClass T (q : ℤ) hgT)).mp (hB.trans hA.symm)
  haveI : IsIso (homologyMap b (q : ℤ) ≫ eS.hom) := by rw [he]; infer_instance
  have hbq : QuasiIsoAt b (q : ℤ) :=
    (quasiIsoAt_iff_isIso_homologyMap b (q : ℤ)).mpr
      (IsIso.of_isIso_comp_right (homologyMap b (q : ℤ)) eS.hom)
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = (q : ℤ)
  · subst i
    exact hbq
  · have hT : T.ExactAt i := (exactAt_iff_of_quasiIsoAt a i).mpr (hoff i hi)
    have hS : S.ExactAt i := ShortComplex.exact_of_isZero_X₂ _
      (F.map_isZero (isZero_single_obj_X (.up ℤ) (q : ℤ) H i hi))
    exact (quasiIsoAt_iff_exactAt b i hT).mpr hS

end ArithCoh.SerreLambda

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.PNCoh

namespace ArithCoh.SerreLambda

local instance {Y : Scheme.{0}} (V : Y.Opens) :
    Functor.PreservesZeroMorphisms (C := Y.Modules)
      (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)) where
  map_zero _ _ := rfl

local instance {Y : Scheme.{0}} (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

section Presented

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

include hL

/-- Affine exactness transfers from the original nonnegative row to its
actual integer-indexed extension, including all negative degrees. -/
theorem s3bSerreExtendedDualComplex_affine_exactAt_of_ne_codimension
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
    (i : ℤ) (hi : i ≠ (C.codimension : ℤ)) :
    (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℤ)).obj (s3bSerreExtendedDualComplex C L)).ExactAt i := by
  exact serreMapExtendedComplex_exactAt_of_ne
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension
    (fun q hq => s3bDualSheafSectionComplex_affine_exactAt_of_ne_codimension
      C.embedding L C.regularImmersion hL V hV q hq) i hi

/-- Evaluation of the exact canonical truncation inclusion is a
quasi-isomorphism on every affine ambient open. -/
theorem s3bSerreTruncationι_affine_quasiIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℤ)).map (s3bSerreTruncationι C L)) := by
  exact serreMappedTruncationι_quasiIso
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension
    (fun i hi => s3bSerreExtendedDualComplex_affine_exactAt_of_ne_codimension
      C L hL V hV i (by omega))

/-- Evaluation of the exact original Serre-projection arrow is a
quasi-isomorphism. Its top homology map is fixed by the passed original
affine representative projection, without choosing any inverse comparison. -/
theorem s3bSerreTruncationToSingle_affine_quasiIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℤ)).map (s3bSerreTruncationToSingle C L hL)) := by
  refine serreMappedTruncationToSingle_quasiIso
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension
    (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualIncomingBoundary_comp (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL)
    (s3bSerreAffineHomologyIso C L hL V hV) ?_
    (s3bSerreExtendedDualComplex_affine_exactAt_of_ne_codimension C L hL V hV)
  simpa only [s3bDualCycleSectionHomologyMap, Category.assoc] using
    s3bSerreAffineHomologyIso_projection C L hL V hV

/-- The evaluated top component retains the literal original geometric
cycle projection, after the standard single-object normalization. -/
theorem s3bSerreTruncationToSingle_affine_projection
    (V : (space (𝓞 K) C.dimension).Opens) :
    let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
    E.map ((s3bSerreTruncationToSingle C L hL).f (C.codimension : ℤ)) ≫
      E.map (HomologicalComplex.singleObjXSelf (.up ℤ) (C.codimension : ℤ)
        ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))).hom =
      E.map (s3bSerreTruncationCycleLift C L) ≫ E.map (s3bSerreCycleMap C L hL) := by
  dsimp only
  rw [← Functor.map_comp, s3bSerreTruncationToSingle_f_top, Functor.map_comp]

/-- The literal left arrow evaluated on each nonempty standard
intersection is a quasi-isomorphism, ready for the actual Čech row. -/
theorem s3bSerreTruncationι_stdInter_quasiIso
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf
      (op (stdInter (𝓞 K) C.dimension I))).mapHomologicalComplex
        (.up ℤ)).map (s3bSerreTruncationι C L)) :=
  s3bSerreTruncationι_affine_quasiIso C L hL (stdInter (𝓞 K) C.dimension I)
    (isAffineOpen_stdInter hI)

/-- The literal right arrow evaluated on each nonempty standard
intersection is a quasi-isomorphism with the prescribed Serre projection. -/
theorem s3bSerreTruncationToSingle_stdInter_quasiIso
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf
      (op (stdInter (𝓞 K) C.dimension I))).mapHomologicalComplex
        (.up ℤ)).map (s3bSerreTruncationToSingle C L hL)) :=
  s3bSerreTruncationToSingle_affine_quasiIso C L hL (stdInter (𝓞 K) C.dimension I)
    (isAffineOpen_stdInter hI)

end Presented

/-- The arithmetic affine left-arrow endpoint derives finite presentation
from the original supplied line frames. -/
theorem arithmeticS3BSerreTruncationι_affine_quasiIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℤ)).map (arithmeticS3BSerreTruncationι C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationι_affine_quasiIso C L hL V hV

/-- The arithmetic affine right-arrow endpoint keeps the independently
defined geometric target and the exact original Serre cycle projection. -/
theorem arithmeticS3BSerreTruncationToSingle_affine_quasiIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℤ)).map (arithmeticS3BSerreTruncationToSingle C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationToSingle_affine_quasiIso C L hL V hV

/-- Arithmetic evaluation of the exact left arrow on the actual standard
intersection, with finite presentation discharged from the line frames. -/
theorem arithmeticS3BSerreTruncationι_stdInter_quasiIso
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf
      (op (stdInter (𝓞 K) C.dimension I))).mapHomologicalComplex
        (.up ℤ)).map (arithmeticS3BSerreTruncationι C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationι_stdInter_quasiIso C L hL I hI

/-- Arithmetic evaluation of the exact original Serre-projection arrow
on each nonempty standard intersection, including codimension zero. -/
theorem arithmeticS3BSerreTruncationToSingle_stdInter_quasiIso
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf
      (op (stdInter (𝓞 K) C.dimension I))).mapHomologicalComplex
        (.up ℤ)).map (arithmeticS3BSerreTruncationToSingle C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationToSingle_stdInter_quasiIso C L hL I hI

end ArithCoh.SerreLambda
