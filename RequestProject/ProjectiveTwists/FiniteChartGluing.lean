module

public import RequestProject.Geometry.TwoChartCharts

/-!
# Actual module-sheaf gluing over a family of charts

Sections are actual compatible tuples of structure-sheaf sections. The sheaf
condition and linear local-coordinate equivalences are proved from the cocycle.
The transition convention is `a_i = g_ij * a_j`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}} {ι : Type u}

/-- Ring-valued cocycle, with coherence tested on any common subopen.
For projective space these fields must be proved for actual coordinate-ratio sections.
The all-pairs cocycle and identity imply invertibility on each intersection. -/
structure ChartCocycle (U : ι → X.Opens) where
  transition : ∀ i j, Γ(X, U i ⊓ U j)
  identity : ∀ i (W : X.Opens) (h : W ≤ U i),
    resO (le_inf h h) (transition i i) = 1
  composition : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    resO (le_inf hi hj) (transition i j) * resO (le_inf hj hk) (transition j k) =
      resO (le_inf hi hk) (transition i k)

variable (U : ι → X.Opens) (g : ChartCocycle U)

/-- All chart components satisfying the actual overlap equalities. -/
def chartSub (W : X.Opens) : AddSubgroup (∀ i, Γ(X, W ⊓ U i)) where
  carrier := {a | ∀ i j, resO (twoChart_le₁ (U i) (U j) W) (a i) =
    resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) *
      resO (twoChart_le₂ (U i) (U j) W) (a j)}
  add_mem' := by
    intro a b ha hb i j
    change resO _ (a i + b i) = resO _ _ * resO _ (a j + b j)
    rw [map_add, map_add, ha i j, hb i j, mul_add]
  zero_mem' := by intro i j; simp
  neg_mem' := by
    intro a ha i j
    change resO _ (-a i) = resO _ _ * resO _ (-a j)
    rw [map_neg, map_neg, ha i j, mul_neg]

abbrev ChartSec (W : X.Opens) : Type u := chartSub U g W

variable {U g}
lemma ChartSec.compat {W : X.Opens} (s : ChartSec U g W) (i j : ι) :
    resO (twoChart_le₁ (U i) (U j) W) (s.1 i) =
      resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) *
        resO (twoChart_le₂ (U i) (U j) W) (s.1 j) := s.2 i j

@[ext] lemma ChartSec.ext' {W : X.Opens} {s t : ChartSec U g W}
    (h : ∀ i, s.1 i = t.1 i) : s = t := Subtype.ext (funext h)

instance (W : X.Opens) : SMul Γ(X, W) (ChartSec U g W) where
  smul r s := ⟨fun i => resO inf_le_left r * s.1 i, by
    intro i j
    show resO _ (resO _ r * s.1 i) = resO _ _ * resO _ (resO _ r * s.1 j)
    simp only [map_mul, resO_resO]
    rw [s.compat i j]
    ring⟩

@[simp] lemma ChartSec.smul_apply {W : X.Opens} (r : Γ(X, W))
    (s : ChartSec U g W) (i : ι) : (r • s).1 i = resO inf_le_left r * s.1 i := rfl

instance (W : X.Opens) : Module Γ(X, W) (ChartSec U g W) where
  one_smul s := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (1 : Γ(X, W)) * s.1 i = s.1 i
    rw [map_one, one_mul]
  mul_smul r r' s := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r * r') * s.1 i =
      resO inf_le_left r * (resO inf_le_left r' * s.1 i)
    rw [map_mul, mul_assoc]
  smul_zero r := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r * 0 = 0
    exact mul_zero _
  smul_add r s t := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r * (s.1 i + t.1 i) =
      resO inf_le_left r * s.1 i + resO inf_le_left r * t.1 i
    exact mul_add _ _ _
  add_smul r r' s := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r + r') * s.1 i =
      resO inf_le_left r * s.1 i + resO inf_le_left r' * s.1 i
    rw [map_add, add_mul]
  zero_smul s := by
    apply ChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (0 : Γ(X, W)) * s.1 i = 0
    rw [map_zero, zero_mul]

/-- Restrictions are componentwise actual restrictions of `𝒪_X`. -/
def chartRes {W W' : X.Opens} (h : W' ≤ W) : ChartSec U g W →+ ChartSec U g W' where
  toFun s := ⟨fun i => resO (inf_le_inf_right (U i) h) (s.1 i), by
    intro i j
    have hh := congrArg (resO (inf_le_inf_right (U i ⊓ U j) h)) (s.compat i j)
    show resO _ (resO _ (s.1 i)) = resO _ _ * resO _ (resO _ (s.1 j))
    simpa only [map_mul, resO_resO] using hh⟩
  map_zero' := by apply ChartSec.ext'; intro i; exact map_zero _
  map_add' s t := by apply ChartSec.ext'; intro i; exact map_add _ _ _

@[simp] lemma chartRes_apply {W W' : X.Opens} (h : W' ≤ W)
    (s : ChartSec U g W) (i : ι) :
    (chartRes h s).1 i = resO (inf_le_inf_right (U i) h) (s.1 i) := rfl

variable (U g)
def chartPresheaf : TopCat.Presheaf Ab X where
  obj W := AddCommGrpCat.of (ChartSec U g W.unop)
  map f := AddCommGrpCat.ofHom (chartRes f.unop.le)
  map_id W := by ext s i; simp
  map_comp f f' := by ext s i; simp

/-- Sheafness is proved by gluing each coordinate with the structure sheaf. -/
theorem chart_isSheaf : (chartPresheaf U g).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ Ws sf hcompat
  have sfc : ∀ a b, chartRes (g := g) (inf_le_left : Ws a ⊓ Ws b ≤ Ws a) (sf a) =
      chartRes (g := g) (inf_le_right : Ws a ⊓ Ws b ≤ Ws b) (sf b) := hcompat
  have hle : ∀ (Z : X.Opens) a b,
      (Ws a ⊓ Z) ⊓ (Ws b ⊓ Z) ≤ (Ws a ⊓ Ws b) ⊓ Z := fun Z a b =>
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have hcov : ∀ Z : X.Opens, (⨆ a, Ws a) ⊓ Z ≤ ⨆ a, (Ws a ⊓ Z) := fun Z => by
    rw [iSup_inf_eq]
  have component_gluing : ∀ i, ∃! A : Γ(X, (⨆ a, Ws a) ⊓ U i),
      ∀ a, resO (inf_le_inf_right (U i) (le_iSup Ws a)) A = (sf a).1 i := by
    intro i
    exact X.sheaf.existsUnique_gluing' (fun a => Ws a ⊓ U i) ((⨆ a, Ws a) ⊓ U i)
      (fun a => homOfLE (inf_le_inf_right (U i) (le_iSup Ws a))) (hcov (U i))
      (fun a => (sf a).1 i) (by
        intro a b
        have hh := congrArg (fun s => resO (hle (U i) a b) (s.1 i)) (sfc a b)
        simpa only [chartRes_apply, resO_resO] using hh)
  choose A hA hAu using component_gluing
  have hAA : ∀ i j,
      resO (twoChart_le₁ (U i) (U j) (⨆ a, Ws a)) (A i) =
        resO (twoChart_le₃ (U i) (U j) (⨆ a, Ws a)) (g.transition i j) *
          resO (twoChart_le₂ (U i) (U j) (⨆ a, Ws a)) (A j) := by
    intro i j
    refine X.sheaf.eq_of_locally_eq' (fun a => Ws a ⊓ (U i ⊓ U j))
      ((⨆ a, Ws a) ⊓ (U i ⊓ U j))
      (fun a => homOfLE (inf_le_inf_right _ (le_iSup Ws a))) (hcov _) _ _ (fun a => ?_)
    change resO _ (resO _ (A i)) = resO _ (resO _ _ * resO _ (A j))
    have hi := congrArg (resO (twoChart_le₁ (U i) (U j) (Ws a))) (hA i a)
    have hj := congrArg (resO (twoChart_le₂ (U i) (U j) (Ws a))) (hA j a)
    simp only [resO_resO] at hi hj
    simp only [map_mul, resO_resO]
    rw [hi, hj, (sf a).compat i j]
  refine ⟨(⟨A, hAA⟩ : ChartSec U g (⨆ a, Ws a)), fun a => ?_, fun s hs => ?_⟩
  · change chartRes (le_iSup Ws a) _ = sf a
    exact ChartSec.ext' (fun i => hA i a)
  · have hs' : ∀ a, chartRes (g := g) (le_iSup Ws a) s = sf a := hs
    exact ChartSec.ext' (fun i => hAu i (s.1 i) (fun a => congrArg (fun t => t.1 i) (hs' a)))

instance chartModuleInst (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.val.obj W) ((chartPresheaf U g).obj W) :=
  inferInstanceAs (Module Γ(X, W.unop) (ChartSec U g W.unop))

def chartPresheafOfModules : PresheafOfModules X.ringCatSheaf.val :=
  PresheafOfModules.ofPresheaf (chartPresheaf U g) (by
    intro W W' f r m
    apply ChartSec.ext'
    intro i
    change resO _ (resO _ r * m.1 i) = resO _ (resO _ r) * resO _ (m.1 i)
    simp only [map_mul, resO_resO])

/-- Actual sheaf of modules, with no presumed local-section equivalences. -/
def chartModule : X.Modules where
  val := chartPresheafOfModules U g
  isSheaf := chart_isSheaf U g

variable {U}
/-- Canonical chart-coordinate map on every subopen of `U i`.
Its inverse is explicitly `(g_ji * c)_j`, verified by the cocycle. -/
def chartSections (i : ι) {W : X.Opens} (hW : W ≤ U i) :
    ChartSec U g W ≃ₗ[Γ(X, W)] Γ(X, W) where
  toFun s := resO (le_inf le_rfl hW) (s.1 i)
  invFun c := ⟨fun j =>
      resO (le_inf inf_le_right (inf_le_left.trans hW)) (g.transition j i) *
        resO inf_le_left c, by
    intro j k
    show resO _ (resO _ _ * resO _ c) = resO _ _ * resO _ (resO _ _ * resO _ c)
    simp only [map_mul, resO_resO]
    rw [← mul_assoc, g.composition j k i (W ⊓ (U j ⊓ U k))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
      (inf_le_left.trans hW)]⟩
  map_add' s t := map_add _ _ _
  map_smul' r s := by
    change resO _ (resO _ r * s.1 i) = r * resO _ (s.1 i)
    simp only [map_mul, resO_resO, resO_refl]
  left_inv s := by
    apply ChartSec.ext'
    intro j
    have hc := congrArg (resO (le_inf inf_le_left
      (le_inf inf_le_right (inf_le_left.trans hW)) : W ⊓ U j ≤ W ⊓ (U j ⊓ U i)))
      (s.compat j i)
    simp only [map_mul, resO_resO, resO_refl] at hc
    change resO _ _ * resO _ (resO _ (s.1 i)) = s.1 j
    simpa only [resO_resO] using hc.symm
  right_inv c := by
    change resO _ (resO _ (g.transition i i) * resO _ c) = c
    simp only [map_mul, resO_resO, resO_refl]
    rw [g.identity i W hW, one_mul]

@[simp] lemma chartSections_apply (i : ι) {W : X.Opens} (hW : W ≤ U i)
    (s : ChartSec U g W) : chartSections g i hW s = resO (le_inf le_rfl hW) (s.1 i) := rfl

lemma chartSections_res (i : ι) {W W' : X.Opens} (hW : W ≤ U i) (h : W' ≤ W)
    (s : ChartSec U g W) :
    chartSections g i (h.trans hW) (chartRes h s) = resO h (chartSections g i hW s) := by
  simp only [chartSections_apply, chartRes_apply, resO_resO]

lemma chartSections_transition (i j : ι) {W : X.Opens} (hW : W ≤ U i ⊓ U j)
    (s : ChartSec U g W) :
    chartSections g i (hW.trans inf_le_left) s =
      resO hW (g.transition i j) * chartSections g j (hW.trans inf_le_right) s := by
  have hc := congrArg (resO (le_inf le_rfl hW : W ≤ W ⊓ (U i ⊓ U j))) (s.compat i j)
  simp only [map_mul, resO_resO] at hc
  exact hc

/-- Actual restricted sheaf trivialization, using the same proven coordinate map. -/
def chartRestrictApp (i : ι) (W' : (U i).toScheme.Opens) :
    Γ((chartModule U g).restrict (U i).ι, W') ≃ₗ[Γ((U i).toScheme, W')]
      Γ((U i).toScheme, W') where
  toFun s := ((U i).ι.appIso W').hom (chartSections g i ((U i).ι_image_le W') s)
  invFun c := (chartSections g i ((U i).ι_image_le W')).symm (((U i).ι.appIso W').inv c)
  map_add' s t := by rw [map_add, map_add]
  map_smul' r s := by
    change ((U i).ι.appIso W').hom (chartSections g i _
      ((((U i).ι.appIso W').inv r : Γ(X, (U i).ι ''ᵁ W')) •
        (show ChartSec U g ((U i).ι ''ᵁ W') from s))) =
      r * ((U i).ι.appIso W').hom (chartSections g i _ s)
    rw [map_smul, smul_eq_mul, map_mul, Iso.inv_hom_id_apply]
  left_inv s := by simp only [Iso.hom_inv_id_apply, LinearEquiv.symm_apply_apply]
  right_inv c := by simp only [LinearEquiv.apply_symm_apply, Iso.inv_hom_id_apply]

def chartRestrictIso (i : ι) :
    (chartModule U g).restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W' => (chartRestrictApp g i W'.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        change ((U i).ι.appIso W₂.unop).hom (chartSections g i _
            (chartRes ((U i).ι.opensFunctor.map f.unop).le s)) =
          (U i).toScheme.presheaf.map f
            (((U i).ι.appIso W₁.unop).hom (chartSections g i _ s))
        rw [chartSections_res]
        exact appIso_hom_res (U i).ι f.unop _))

end ArithCoh.Geom
