module

public import FaltingsRRFullCechCohomologyCompatibility

/-! Coefficient naturality of the existing full Čech-to-sheaf-cohomology
comparisons used in the arithmetic RR construction. No comparison is replaced. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SheafCoh
  ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  {R : Type} [CommRing R]
  {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (σ : SheafRAction R G) (O : OpenSys X ι)

/-- The actual cochain underlying an abstract cycle, without a new comparison. -/
private def fullCechOriginalCycle (n : ℕ) (c : (sheafCechComplex ρ O).cycles n) :
    baseCechCycles ρ O (n + 1) :=
  ⟨(sheafCechComplex ρ O).iCycles n c, by
    have h := congrArg (fun g : (sheafCechComplex ρ O).cycles n ⟶
        (sheafCechComplex ρ O).X (n + 1) => g c)
      ((sheafCechComplex ρ O).iCycles_d n (n + 1))
    simpa [sheafCechComplex, systemCechComplex, CochainComplex.of] using h⟩

private theorem fullCechOriginalCycle_map (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r) (n : ℕ)
    (c : (sheafCechComplex ρ O).cycles n) :
    (fullCechOriginalCycle σ O n
      (HomologicalComplex.cyclesMap (sheafCechComplexMap ρ O σ f hf) n c)).val.val =
      mapCochain f O (fullCechOriginalCycle ρ O n c).val.val := by
  have h := congrArg (fun g : (sheafCechComplex ρ O).cycles n ⟶
      (sheafCechComplex σ O).X n => g c)
    (HomologicalComplex.cyclesMap_i (sheafCechComplexMap ρ O σ f hf) n)
  exact congrArg Subtype.val h

/-- The original quotient comparison takes a cycle to its actual quotient class. -/
private theorem fullCechPositiveHomologyQuotient_π (m : ℕ)
    (c : (sheafCechComplex ρ O).cycles (m + 1)) :
    fullCechPositiveHomologyQuotient ρ O m
      ((sheafCechComplex ρ O).homologyπ (m + 1) c) =
      Submodule.Quotient.mk (fullCechOriginalCycle ρ O (m + 1) c) := by
  change (((sheafCechComplex ρ O).homologyπ (m + 1) ≫
      ((sheafCechComplex ρ O).homologyIsoSc' m (m + 1) (m + 2)
        (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap (fullCechShortComplexIso ρ O m).hom ≫
      (fullCechShortComplex ρ O m).moduleCatHomologyIso.hom) c) = _
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  change Submodule.Quotient.mk
      ((fullCechShortComplex ρ O m).moduleCatCyclesIso.hom
        (ShortComplex.cyclesMap (fullCechShortComplexIso ρ O m).hom
          (((sheafCechComplex ρ O).cyclesIsoSc' m (m + 1) (m + 2)
            (by simp) (by simp)).hom c))) = _
  congr 1
  apply Subtype.ext
  change ((((sheafCechComplex ρ O).cyclesIsoSc' m (m + 1) (m + 2)
      (by simp) (by simp)).hom ≫
      ShortComplex.cyclesMap (fullCechShortComplexIso ρ O m).hom ≫
      (fullCechShortComplex ρ O m).moduleCatCyclesIso.hom ≫
      (fullCechShortComplex ρ O m).moduleCatLeftHomologyData.i) c) =
    (sheafCechComplex ρ O).iCycles (m + 1) c
  simp [fullCechShortComplexIso]
  rfl

private theorem fullCechZeroHomologyCycles_π
    (c : (sheafCechComplex ρ O).cycles 0) :
    fullCechZeroHomologyCycles ρ O ((sheafCechComplex ρ O).homologyπ 0 c) =
      fullCechOriginalCycle ρ O 0 c := by
  apply Subtype.ext
  simp only [fullCechZeroHomologyCycles, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, CategoryTheory.Iso.toLinearEquiv_apply,
    Iso.trans_hom, Iso.symm_hom]
  change (((sheafCechComplex ρ O).homologyπ 0 ≫
      (asIso ((sheafCechComplex ρ O).homologyπ 0)).inv ≫
      ((sheafCechComplex ρ O).cyclesIsoSc' 0 0 1 (by simp) (by simp)).hom ≫
      ((sheafCechComplex ρ O).sc' 0 0 1).moduleCatCyclesIso.hom ≫
      ((sheafCechComplex ρ O).sc' 0 0 1).moduleCatLeftHomologyData.i) c) =
    (sheafCechComplex ρ O).iCycles 0 c
  simp

private theorem fullCechZeroHomologyCycles_map (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r)
    (x : (sheafCechComplex ρ O).homology 0) :
    (fullCechZeroHomologyCycles σ O
      (HomologicalComplex.homologyMap (sheafCechComplexMap ρ O σ f hf) 0 x)).val.val =
      mapCochain f O (fullCechZeroHomologyCycles ρ O x).val.val := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sheafCechComplex ρ O).homologyπ 0)).mp inferInstance x
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
    ModuleCat.comp_apply, fullCechZeroHomologyCycles_π, fullCechZeroHomologyCycles_π]
  exact fullCechOriginalCycle_map ρ σ O f hf 0 c

private theorem fullCechSectionCocycle_map (f : F ⟶ G) (s : RSec ρ (O.O ∅)) :
    (fullCechSectionCocycle σ O (f.val.app (op (O.O ∅)) s)).val.val =
      mapCochain f O (fullCechSectionCocycle ρ O s).val.val := by
  change (sys G O).d (at0 G O (f.val.app (op (O.O ∅)) s)) =
    mapCochain f O ((sys F O).d (at0 F O s))
  rw [at0_map, d_mapCochain]

variable [EnoughInjectives (Sh X)] [HasExt.{0} (Sh X)]
  (hcov : O.O ∅ ≤ ⨆ i, O.O {i})

private theorem fullCechZeroHomologyEquiv_sections
    (y : (sheafCechComplex ρ O).homology 0) :
    H0AddEquiv F (O.O ∅) (fullCechZeroHomologyEquiv ρ O hcov y) =
      (fullCechSectionsEquiv ρ O hcov).symm (fullCechZeroHomologyCycles ρ O y) := by
  change fullCechH0Sections ρ (O.O ∅) (fullCechZeroHomologyEquiv ρ O hcov y) = _
  simp only [fullCechZeroHomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- Naturality of the existing degree-zero comparison for the actual coefficient
cochain map, retaining the sheaf-axiom comparison and the original H⁰ equivalence. -/
theorem fullCechZeroHomologyEquiv_naturality (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r)
    (x : (sheafCechComplex ρ O).homology 0) :
    fullCechZeroHomologyEquiv σ O hcov
        (HomologicalComplex.homologyMap (sheafCechComplexMap ρ O σ f hf) 0 x) =
      H'map f 0 (O.O ∅) (fullCechZeroHomologyEquiv ρ O hcov x) := by
  apply (H0AddEquiv G (O.O ∅)).injective
  rw [fullCechZeroHomologyEquiv_sections, H'map_apply, H0AddEquiv_comp_mk₀,
    fullCechZeroHomologyEquiv_sections]
  apply (fullCechSectionsEquiv σ O hcov).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [fullCechZeroHomologyCycles_map ρ σ O f hf x]
  change mapCochain f O (fullCechZeroHomologyCycles ρ O x).val.val =
    (fullCechSectionCocycle σ O
      (f.val.app (op (O.O ∅))
        ((fullCechSectionsEquiv ρ O hcov).symm (fullCechZeroHomologyCycles ρ O x)))).val.val
  rw [fullCechSectionCocycle_map]
  congr 1
  exact (congrArg (fun c : baseCechCycles ρ O 1 => c.val.val)
    ((fullCechSectionsEquiv ρ O hcov).apply_symm_apply
      (fullCechZeroHomologyCycles ρ O x))).symm

variable
  (hacycF : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
  (hacycG : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (G.H' j (O.O I)))

/-- Naturality of the existing positive-degree comparison for the actual
coefficient cochain map, by its original cycle-class formula. -/
theorem fullCechPositiveHomologyEquiv_naturality (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r) (m : ℕ)
    (x : (sheafCechComplex ρ O).homology (m + 1)) :
    fullCechPositiveHomologyEquiv σ O hcov hacycG m
        (HomologicalComplex.homologyMap (sheafCechComplexMap ρ O σ f hf) (m + 1) x) =
      H'map f (m + 1) (O.O ∅)
        (fullCechPositiveHomologyEquiv ρ O hcov hacycF m x) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sheafCechComplex ρ O).homologyπ (m + 1))).mp inferInstance x
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
    ModuleCat.comp_apply]
  simp only [fullCechPositiveHomologyEquiv, LinearEquiv.trans_apply,
    fullCechPositiveHomologyQuotient_π, baseCechCohomologyEquiv_mk]
  have hc := fullCechOriginalCycle_map ρ σ O f hf (m + 1) c
  generalize hsrc : fullCechOriginalCycle ρ O (m + 1) c = a at *
  generalize htgt : fullCechOriginalCycle σ O (m + 1)
    (HomologicalComplex.cyclesMap (sheafCechComplexMap ρ O σ f hf) (m + 1) c) = b at *
  obtain ⟨⟨a, ha⟩, hda⟩ := a
  obtain ⟨⟨b, hb⟩, hdb⟩ := b
  dsimp at hc
  subst b
  exact cechClass_map (O := O) (hcov := hcov) f m a ha (congrArg Subtype.val hda)

end ArithCoh.SerreLambda
