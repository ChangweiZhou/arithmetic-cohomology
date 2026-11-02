module

public import RequestProject.Curves.FiniteCech
public import RequestProject.SheafCohomology.MayerVietorisNaturalityActionCompatible
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Round 4D: naturality of the Čech-to-sheaf comparison in the sheaf

The Round-4C comparison `Ȟ¹(W, F) ≃+ H¹(U, F)` (`cechH1_equiv_sheafH1`) goes through an
injective presentation `0 → F → I → Q → 0` and the connecting map of the long exact `Ext`
sequence.  To prove that it is linear for a base-ring action (an action by sheaf endomorphisms,
acting on `H¹` through functoriality of `Ext`) we need it to be **natural in the sheaf**.  This
file proves:

* `extClass_naturality`: for a morphism `φ : S ⟶ S'` of short exact sequences in any abelian
  category, `e_S ∘ φ₁ = φ₃ ∘ e_{S'}` for the extension classes `e_S ∈ Ext¹(S.X₃, S.X₁)`.  Mathlib
  does not contain this statement; it is proved in the derived category (completion of a morphism
  of distinguished triangles, uniqueness from the vanishing `Hom(A[1], B) = 0` for objects of the
  heart of the canonical t-structure).
* `connectingSections_naturality`, `H1_equiv_coker_sections_naturality`: the sections form of the
  connecting map and the cokernel description of `H¹` are natural.
* `cechH0_equiv_sheafH0_naturality`, `cechH1_equiv_sheafH1_naturality`: the Čech comparison
  isomorphisms in degrees `0` and `1` commute with the maps induced by a morphism of sheaves
  `ψ : F ⟶ G` (on Čech cochains: `ψ` sectionwise; on sheaf cohomology: `H'map ψ`, i.e. composition
  with `Ext.mk₀ ψ`).

All cohomology here is Mathlib's derived-functor sheaf cohomology `Sheaf.H'`.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Category Limits DerivedCategory Pretriangulated Opposite TopologicalSpace

namespace ArithCoh.SheafCoh

/-! ### Naturality of the extension class -/

section ExtClass

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Naturality of the extension class of a short exact sequence.** For a morphism
`φ : S ⟶ S'` of short exact sequences, `e_S · φ₁ = φ₃ · e_{S'}` in `Ext¹(S.X₃, S'.X₁)`. -/
theorem extClass_naturality {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') :
    hS.extClass.comp (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ φ.τ₃).comp hS'.extClass (zero_add 1) := by
  letI := HasDerivedCategory.standard C
  ext
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hS'.singleTriangle_distinguished
    ((singleFunctor C 0).map φ.τ₁) ((singleFunctor C 0).map φ.τ₂)
    (by simp [← Functor.map_comp, φ.comm₁₂])
  let c' : hS.singleTriangle.obj₃ ⟶ hS'.singleTriangle.obj₃ := (singleFunctor C 0).map φ.τ₃
  have hc : c = c' := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hS.singleTriangle_distinguished (c - c') (by
      simp only [Preadditive.comp_sub, hc1, c']
      simp [← Functor.map_comp, φ.comm₂₃])
    rw [hg]
    have : g = 0 := by
      dsimp at g
      have : TStructure.t.IsLE (((singleFunctor C 0).obj S.X₁)⟦(1:ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      exact TStructure.t.zero g (-1) 0
    rw [this, comp_zero]
  subst hc
  simpa [c'] using hc2

end ExtClass

/-! ### Naturality of the cokernel description of `H¹` -/

section Coker

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {S S' : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact) (hS' : S'.ShortExact)
  (φ : S ⟶ S') (U : C)

/-- The connecting map `Q(U) → H¹(U, F)` is natural for morphisms of short exact sequences. -/
theorem connectingSections_naturality (q : S.X₃.val.obj (op U)) :
    H'map φ.τ₁ 1 U (connectingSections hS U q) =
      connectingSections hS' U (φ.τ₃.val.app (op U) q) := by
  change (((H0AddEquiv S.X₃ U).symm q).comp hS.extClass (zero_add 1)).comp
      (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1) =
    ((H0AddEquiv S'.X₃ U).symm (φ.τ₃.val.app (op U) q)).comp hS'.extClass (zero_add 1)
  have h0 : (H0AddEquiv S'.X₃ U).symm (φ.τ₃.val.app (op U) q) =
      ((H0AddEquiv S.X₃ U).symm q).comp (Abelian.Ext.mk₀ φ.τ₃) (add_zero 0) := by
    apply (H0AddEquiv S'.X₃ U).injective
    rw [H0AddEquiv_comp_mk₀, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [h0, Abelian.Ext.comp_assoc_of_third_deg_zero, extClass_naturality hS hS' φ,
    Abelian.Ext.comp_assoc_of_second_deg_zero]

omit [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
lemma sectionsG_naturality_mem :
    (sectionsG (S := S) U).range ≤
      (sectionsG (S := S') U).range.comap (φ.τ₃.val.app (op U)).hom := by
  rintro _ ⟨p, rfl⟩
  refine ⟨φ.τ₂.val.app (op U) p, ?_⟩
  change S'.g.val.app (op U) (φ.τ₂.val.app (op U) p) = φ.τ₃.val.app (op U) (S.g.val.app (op U) p)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← Sheaf.comp_val, ← Sheaf.comp_val, φ.comm₂₃]

/-- The map induced by `φ` on the cokernels `Q(U) ⧸ im I(U)`. -/
def cokerSectionsMap : (S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range) →+
    (S'.X₃.val.obj (op U) ⧸ (sectionsG (S := S') U).range) :=
  QuotientAddGroup.map _ _ (φ.τ₃.val.app (op U)).hom (sectionsG_naturality_mem φ U)

/-- **Naturality of `H¹(U, F) ≃ Q(U) ⧸ im I(U)`.** -/
theorem H1_equiv_coker_sections_naturality [Injective S.X₂] [Injective S'.X₂]
    (x : S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range) :
    H1_equiv_coker_sections hS' U (cokerSectionsMap φ U x) =
      H'map φ.τ₁ 1 U (H1_equiv_coker_sections hS U x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change connectingSections hS' U (φ.τ₃.val.app (op U) q) = H'map φ.τ₁ 1 U
    (connectingSections hS U q)
  rw [connectingSections_naturality hS hS' φ U q]

end Coker

/-! ### Naturality of the Čech comparison -/

section Cech

variable {X : TopCat.{u}} {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ψ : F ⟶ G) {κ : Type u} {W : κ → Opens X}

/-- `ψ` maps Čech `1`-cocycles to cocycles. -/
lemma cechMap1_mem_cechZ1 (z : cechZ1 F W) :
    cechMap1 (W := W) ψ (z : CechC1 F W) ∈ cechZ1 G W := by
  have hz := (mem_cechZ1 _).1 z.2
  rw [mem_cechZ1]
  intro i j k
  simp only [cechMap1_apply, ← sres_naturality, ← map_add, hz]

variable (W) in
/-- `ψ` on Čech cocycles. -/
def cechZ1Map : cechZ1 F W →+ cechZ1 G W where
  toFun z := ⟨cechMap1 ψ (z : CechC1 F W), cechMap1_mem_cechZ1 ψ z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp] lemma cechZ1Map_coe (z : cechZ1 F W) :
    (cechZ1Map ψ W z : CechC1 G W) = cechMap1 ψ (z : CechC1 F W) := rfl

lemma cechZ1Map_cechD0Z (b : CechC0 F W) :
    cechZ1Map ψ W (cechD0Z F W b) = cechD0Z G W (cechMap0 ψ b) :=
  Subtype.ext (cechD0_cechMap0 ψ b).symm

variable (W) in
/-- `ψ` on Čech `Ȟ¹`. -/
def cechH1Map : CechH1 F W →+ CechH1 G W :=
  QuotientAddGroup.map _ _ (cechZ1Map ψ W) (by
    rintro _ ⟨b, rfl⟩
    exact ⟨cechMap0 ψ b, (cechZ1Map_cechD0Z ψ b).symm⟩)

lemma cechH1Map_mk (z : cechZ1 F W) :
    cechH1Map ψ W (QuotientAddGroup.mk z) = QuotientAddGroup.mk (cechZ1Map ψ W z) := rfl

variable (W) in
/-- `ψ` on Čech `Ȟ⁰`. -/
def cechH0Map : CechH0 F W →+ CechH0 G W where
  toFun b := ⟨cechMap0 ψ (b : CechC0 F W), by
    rw [mem_CechH0, cechD0_cechMap0, (mem_CechH0 _).1 b.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

/-- **Naturality of `H⁰(U, F) ≃ Ȟ⁰(W, F)`.** -/
theorem cechH0_equiv_sheafH0_naturality (x : F.H' 0 U) :
    cechH0_equiv_sheafH0 (F := G) hWU hcov (H'map ψ 0 U x) =
      cechH0Map ψ W (cechH0_equiv_sheafH0 (F := F) hWU hcov x) := by
  apply Subtype.ext
  funext i
  exact (congrArg (sres G (hWU i)) (H0AddEquiv_comp_mk₀ U x ψ)).trans
    (sres_naturality ψ (hWU i) _).symm

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- A morphism of short complexes transports Čech lifts. -/
lemma IsCechLift.map
    {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (φ : S ⟶ S') {z : CechC1 S.X₁ W} {b : CechC0 S.X₂ W} {q : S.X₃.val.obj (op U)}
    (h : IsCechLift hWU z b q) :
    IsCechLift hWU (cechMap1 φ.τ₁ z) (cechMap0 φ.τ₂ b) (φ.τ₃.val.app _ q) := by
  have e12 : ∀ {V : Opens X} (x : S.X₁.val.obj (op V)),
      S'.f.val.app _ (φ.τ₁.val.app _ x) = φ.τ₂.val.app _ (S.f.val.app _ x) := fun x => by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Sheaf.comp_val, ← Sheaf.comp_val, φ.comm₁₂]
  have e23 : ∀ {V : Opens X} (x : S.X₂.val.obj (op V)),
      S'.g.val.app _ (φ.τ₂.val.app _ x) = φ.τ₃.val.app _ (S.g.val.app _ x) := fun x => by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Sheaf.comp_val, ← Sheaf.comp_val, φ.comm₂₃]
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [cechMap1_apply, cechD0_apply, cechMap0_apply] at this ⊢
    rw [e12, this, map_sub, sres_naturality, sres_naturality]
  · rw [← sres_naturality, h.2 i, cechMap0_apply, e23]

variable [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] [Finite κ]

/-- A morphism of injective presentations `injPres F ⟶ injPres G` extending `ψ`. -/
def injPresMap : injPres F ⟶ injPres G where
  τ₁ := ψ
  τ₂ := Injective.factorThru (ψ ≫ Injective.ι G) (Injective.ι F)
  τ₃ := cokernel.map (Injective.ι F) (Injective.ι G) ψ
    (Injective.factorThru (ψ ≫ Injective.ι G) (Injective.ι F)) (Injective.comp_factorThru _ _)
  comm₁₂ := (Injective.comp_factorThru _ _).symm
  comm₂₃ := by
    change _ ≫ cokernel.π _ = cokernel.π _ ≫ _
    simp

/-- **Naturality of `Ȟ¹(W, F) ≃ H¹(U, F)`** (Round-4C C5) for a morphism of sheaves `ψ : F ⟶ G`
when both satisfy `H¹(Wᵢ, -) = 0`: `cech(ψ_* x) = H'map ψ (cech x)`. -/
theorem cechH1_equiv_sheafH1_naturality (hW1F : ∀ i, Subsingleton (F.H' 1 (W i)))
    (hW1G : ∀ i, Subsingleton (G.H' 1 (W i))) (x : CechH1 F W) :
    cechH1_equiv_sheafH1 (F := G) hWU hcov hW1G (cechH1Map ψ W x) =
      H'map ψ 1 U (cechH1_equiv_sheafH1 (F := F) hWU hcov hW1F x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, q, h⟩ := exists_isCechLift (S := injPres F) hWU hcov z
  have h' := IsCechLift.map hWU (injPresMap ψ) h
  have e1 : cechH1_equiv_sheafH1 (F := F) hWU hcov hW1F (QuotientAddGroup.mk z) =
      H1_equiv_coker_sections (injPres_shortExact F) U (QuotientAddGroup.mk q) := by
    rw [cechH1_equiv_sheafH1_apply]
    exact congrArg _ (cechToCokerFun_eq hWU hcov h)
  have e2 : cechH1_equiv_sheafH1 (F := G) hWU hcov hW1G (cechH1Map ψ W (QuotientAddGroup.mk z)) =
      H1_equiv_coker_sections (injPres_shortExact G) U
        (QuotientAddGroup.mk ((injPresMap ψ).τ₃.val.app _ q)) := by
    have h'' : IsCechLift (S := injPres G) hWU ((cechZ1Map ψ W z : cechZ1 G W) : CechC1 G W)
        (cechMap0 (injPresMap ψ).τ₂ b) ((injPresMap ψ).τ₃.val.app _ q) := h'
    rw [cechH1Map_mk, cechH1_equiv_sheafH1_apply]
    exact congrArg _ (cechToCokerFun_eq (S := injPres G) hWU hcov h'')
  rw [e1, e2]
  exact H1_equiv_coker_sections_naturality (injPres_shortExact F) (injPres_shortExact G)
    (injPresMap ψ) U (QuotientAddGroup.mk q)

end Cech

end ArithCoh.SheafCoh
