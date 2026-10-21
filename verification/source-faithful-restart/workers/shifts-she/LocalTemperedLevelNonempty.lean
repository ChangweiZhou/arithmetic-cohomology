import LocalTemperedLevelArcBound
import LocalTemperedLevelG1
import LocalTemperedLevelLength

/-!
Uniform nonempty height-corrected target balls on the original W-models.
The fixed anchor supplies one finite arc bound. Each refinement lifts an arc and moves an
ACTUAL target fibre point by an actual automorphism. The anchor point at the target endpoint
is not prescribed. No compatible endpoint family is assumed.
Draft, pending the serialized compiler check.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.CurveConfig
open scoped ENNReal

namespace Iut.SourceFaithful.LocalTemperedLevelNonempty

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] {x : R}

section Preservation
variable {X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y)

/-- An actual automorphism over an anchor deck map with identity model map preserves
the ORIGINAL set of components retained by the anchor. -/
theorem retained_preserved (m : P.U ⟶ Q.U) (π : P.U ≅ P.U) (D : Q.U ≅ Q.U)
    (hπm : π.hom ≫ m = m ≫ D.hom) (hD : D.hom.ψ = 𝟙 _)
    (i i' : irreducibleComponents P.Lv.Z)
    (hii' : Pres.sfm P P π.hom '' (curveConfig P.Lv.Z P.hdim).C i =
      (curveConfig P.Lv.Z P.hdim).C i')
    (hi : ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i) :
    ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i' := by
  rintro ⟨y, hy⟩
  apply hi
  refine ⟨y, ?_⟩
  have hcomp : Pres.sfm P Q m ∘ Pres.sfm P P π.hom = Pres.sfm P Q m := by
    funext z
    apply Subtype.ext
    change (π.hom.ψ ≫ m.ψ) z.1 = m.ψ z.1
    rw [← comp_ψ, hπm, comp_ψ, hD, Category.comp_id]
  have himage : Pres.sfm P Q m ''
      (Pres.sfm P P π.hom '' (curveConfig P.Lv.Z P.hdim).C i) =
        Pres.sfm P Q m '' (curveConfig P.Lv.Z P.hdim).C i := by
    rw [← Set.image_comp, hcomp]
  rw [hii', hy] at himage
  exact himage.symm

theorem inverse_over (m : P.U ⟶ Q.U) (π : P.U ≅ P.U) (D : Q.U ≅ Q.U)
    (hπm : π.hom ≫ m = m ≫ D.hom) : π.inv ≫ m = m ≫ D.inv := by
  apply (cancel_mono D.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hπm, ← Category.assoc, π.inv_hom_id, Category.id_comp]

theorem inverse_model_identity (D : Q.U ≅ Q.U) (hD : D.hom.ψ = 𝟙 _) :
    D.inv.ψ = 𝟙 _ := by
  have h := congrArg (fun f => f.ψ) D.hom_inv_id
  rw [comp_ψ, hD, Category.id_comp, id_ψ] at h
  exact h

end Preservation

section ActualPoints
variable [CharZero K] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [IsReduced R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁] [IsAlgClosed Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁

/-- ONE bound from a fixed original anchor works for every refinement and every source
point, provided an actual target fibre point is available. The level Galois transitivity is
the existing finite-etale property; it is not an endpoint-path or arithmetic hypothesis. -/
theorem uniform_corrected_nonempty (ϖ : O) (hϖ : Irreducible ϖ)
    {Y : TempObj O R A} (Q : Pres x Y) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ {X : TempObj O R A} (P : Pres x X) (m : P.U ⟶ Q.U),
        (∀ t t' : P.Lv.L.B →ₐ[R] Ω₁, ∃ σ : P.Lv.L.B ≃ₐ[R] P.Lv.L.B,
          t.comp (σ : P.Lv.L.B →ₐ[R] P.Lv.L.B) = t') →
        ∀ (u : (Φ₀).obj P.U) (v : (Φ₁).obj P.U),
          ∃ γ : (Φ₁).obj P.U,
            HC (P.D.weight ϖ)
              (fun i => ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i)
              (P.vtx V₀ hV₀ u) (P.vtx V₁ hV₁ γ) B := by
  let hX : TemperedFundamentalGroups.SemistableReduction.Statement.HarmonicXS.{u} :=
    TemperedFundamentalGroups.SemistableReduction.harmonicXS
  let hN : TemperedFundamentalGroups.SemistableReduction.Statement.NodeOfTwoComponents.{u} :=
    TemperedFundamentalGroups.SemistableReduction.nodeOfTwoComponents
  obtain ⟨B, hB, hbound⟩ := LocalTemperedLevelArcBound.fixed_model_deck_arc_bound Q ϖ
  refine ⟨B, hB, ?_⟩
  intro X P m hgal u v
  let ν : irreducibleComponents P.Lv.Z → Prop :=
    fun i => ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i
  have hns : P.NoPt := LocalTemperedLevelG1.noPointComponents P
  obtain ⟨t₁, ht₁, hν₁⟩ := LocalTemperedLevelG1.exists_retained_tree P Q m
  let e₀ := P.ecov (Quotient.out u : PreFibre Ω₀ V₀ hV₀ P.U).1.2
  let e₁ := P.ecov (Quotient.out v : PreFibre Ω₁ V₁ hV₁ P.U).1.2
  obtain ⟨b₀, hb₀⟩ := exists_near e₀.1.2
  obtain ⟨b₁, hb₁⟩ := exists_near e₁.1.2
  obtain ⟨μ, hμ₀, hμ⟩ := WData.exists_weight_pos hX hN ϖ hϖ (X := P.U) P.D P.hdim
  have hmin : ∀ b : (curveConfig P.Lv.Z P.hdim).Tree
      (universalCovering.root P.hdim P.z₀), IsComp b →
      ∃ W, PWalk b W ∧ IsComp (pend b W) ∧ ν (lab (pend b W)) ∧
        cost (P.D.weight ϖ) W = dN (P.D.weight ϖ) ν b := by
    intro b hb
    apply exists_dN_eq (WData.weight_ne_top P.D ϖ) hμ₀ hμ ν hb
    obtain ⟨L, hL, hend⟩ := exists_pWalk_of_isComp hb ht₁
    exact ⟨L, hL, hend ▸ ht₁, hend ▸ hν₁⟩
  obtain ⟨W₀, hW₀, hn₀, hνn₀, hcW₀⟩ := hmin b₀ hb₀.isComp
  obtain ⟨W₁, hW₁, hn₁, hνn₁, hcW₁⟩ := hmin b₁ hb₁.isComp
  generalize hn₀def : pend b₀ W₀ = n₀ at hn₀ hνn₀
  generalize hn₁def : pend b₁ W₁ = n₁ at hn₁ hνn₁
  obtain ⟨i₀, hi₀⟩ := hn₀
  obtain ⟨i₁, hi₁⟩ := hn₁
  have hnc₀ : ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i₀ :=
    lab_of hi₀ ▸ hνn₀
  have hnc₁ : ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i₁ :=
    lab_of hi₁ ▸ hνn₁
  obtain ⟨j₀, hj₀, _⟩ := map_gen_of_not_contr (covMap_fst P Q m) (P.hNC Q m) hi₀ hnc₀
  obtain ⟨j₁, hj₁, _⟩ := map_gen_of_not_contr (covMap_fst P Q m) (P.hNC Q m) hi₁ hnc₁
  obtain ⟨D, hD, L₀, hL₀, hcL₀, hDmove⟩ :=
    hbound (img (covMap P Q m) n₀) (img (covMap P Q m) n₁)
      ⟨j₀, hj₀⟩ ⟨j₁, hj₁⟩
  obtain ⟨L, hL, hcL, ⟨i₂, hi₂⟩, hnc₂, himg₂⟩ :=
    P.isWalkLifting Q hX hN ϖ hϖ m n₀ ⟨i₀, hi₀⟩
      (by rw [lab_of hi₀]; exact hnc₀) L₀ hL₀
  rw [lab_of hi₂] at hnc₂
  generalize hn₂def : pend n₀ L = n₂ at hi₂ hnc₂ himg₂
  have hmove : covMap Q Q D.hom (covMap P Q m (gen n₁)) =
      covMap P Q m (gen n₂) := by
    rw [P.covMap_gen Q m hi₁ hnc₁, hDmove, P.covMap_gen Q m hi₂ hnc₂]
    exact congrArg gen himg₂.symm
  let t : P.Lv.L.B →ₐ[R] Ω₁ := (Quotient.out v : PreFibre Ω₁ V₁ hV₁ P.U).1.1
  have hI4 : P.HasI4 Q m := by
    intro a b hc himg
    exact exists_aut_image_eq_of_pres P Q t (fun t' => hgal t t') m a.2 b.2 hc himg
  obtain ⟨π, hπm, hπn⟩ := P.exists_iso_over Q t hgal m D.hom hns
    hI4 hi₁ hi₂ hnc₂ hmove
  refine ⟨(Φ₁).map π.hom v, ?_⟩
  change HC (P.D.weight ϖ) ν _ _ B
  have hcπ := P.iso_not_contr P π hns
  obtain ⟨ib, hib⟩ := hb₁.isComp
  obtain ⟨ib', hib', _⟩ := map_gen_of_not_contr
    (covMap_fst P P π.hom) (P.hNC P π.hom) hib (hcπ ib)
  let b₁' := img (covMap P P π.hom) b₁
  have hvtx : P.vtx V₁ hV₁ ((Φ₁).map π.hom v) =
      (covMap P P π.hom e₁).1.2 := vtx_map V₁ hV₁ P P π.hom v
  have hnear' : Near (P.vtx V₁ hV₁ ((Φ₁).map π.hom v)) b₁' := by
    rw [hvtx]
    exact (below_map_gen (continuous_covMap P P π.hom) hb₁).near ⟨ib', hib'⟩
  have himgn : img (covMap P P π.hom) n₁ = n₂ := by
    rw [img, hπn, gen_snd_of_inl hi₂ (curveConfig_η_notMem_S P.hdim i₂)]
  obtain ⟨Y', L₂, hY', hL₂, hend₂, hcost₂⟩ := exists_walk_img
    (continuous_covMap P P π.hom) (covMap_fst P P π.hom) (P.hNC P π.hom)
    (curveConfig_injective_C P.hdim)
    (WData.isHarmonicWeight hX hN ϖ hϖ π.hom P.D P.D P.hdim P.hdim) ⟨ib, hib⟩
    (by rw [lab_of hib]; exact hcπ ib) hW₁ n₂
    (by rw [hn₁def, himgn]; exact .inl rfl)
  have hYeq : Y' = n₂ := by
    rcases hY' with ⟨h, _⟩ | ⟨⟨s, hs⟩, _⟩
    · exact h
    · rw [hi₂] at hs
      cases hs
  rw [hYeq] at hend₂
  obtain ⟨hrev, hrevend⟩ := PWalk.prev hL₂
  rw [hend₂] at hrev hrevend
  have hbb : img (covMap P P π.inv) b₁' = b₁ := by
    rw [img, ← P.covMap_gen P π.hom hib (hcπ ib), Pres.covMap_inv_hom,
      gen_snd_of_inl hib (curveConfig_η_notMem_S P.hdim ib)]
  have hdN : dN (P.D.weight ϖ) ν b₁ ≤ dN (P.D.weight ϖ) ν b₁' := by
    have hpres := retained_preserved P Q m π.symm D.symm
      (inverse_over P Q m π D hπm) (inverse_model_identity Q D hD)
    have h := P.dN_img_le hX hN ϖ hϖ π.symm hns ν hpres (t := b₁') ⟨ib', hib'⟩
    rwa [Iso.symm_hom, hbb] at h
  refine ⟨b₀, b₁', W₀ ++ L ++ prev b₁' L₂, hb₀, hnear', ?_, ?_, ?_⟩
  · rw [pWalk_append, pWalk_append, pend_append, hn₀def, hn₂def]
    exact ⟨⟨hW₀, hn₀def ▸ hL⟩, hrev⟩
  · rw [pend_append, pend_append, hn₀def, hn₂def]
    exact hrevend
  · rw [cost_append, cost_append, cost_prev, hcW₀]
    calc dN (P.D.weight ϖ) ν b₀ + cost (P.D.weight ϖ) L + cost (P.D.weight ϖ) L₂
        ≤ dN (P.D.weight ϖ) ν b₀ + B + dN (P.D.weight ϖ) ν b₁' := by
          gcongr
          · exact hcL.trans hcL₀
          · exact hcost₂.trans (hcW₁.le.trans hdN)
      _ = B + dN (P.D.weight ϖ) ν b₀ + dN (P.D.weight ϖ) ν b₁' := by
          rw [add_comm (dN _ ν b₀) B]

end ActualPoints

end Iut.SourceFaithful.LocalTemperedLevelNonempty

#print axioms Iut.SourceFaithful.LocalTemperedLevelNonempty.retained_preserved
#print axioms Iut.SourceFaithful.LocalTemperedLevelNonempty.inverse_over
#print axioms Iut.SourceFaithful.LocalTemperedLevelNonempty.inverse_model_identity
#print axioms Iut.SourceFaithful.LocalTemperedLevelNonempty.uniform_corrected_nonempty
