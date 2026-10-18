module

public import RequestProject.SheafCohomology.H1CriterionCore
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Local Čech condition ⇒ `H¹(U, F) = 0` (sheaves on a topological space)

For an abelian sheaf `F` on a topological space `X` and an open `U`, we say `F` is
*Čech-refinable on `U`* if every open cover of `U` can be refined by a cover `{W_k}` of `U` on
which every Čech 1-cocycle of `F` is a coboundary (`CechRefinable`).

Main result, `H1_subsingleton_of_cechRefinable`: if `F` is Čech-refinable on `U`, then
`H¹(U, F) = 0` in Mathlib's derived-functor sheaf cohomology.

Proof. Embed `F` into an injective sheaf `I` with cokernel `Q`. By `H1_subsingleton_of_surjective`
it is enough to show that `I(U) → Q(U)` is onto. Take `q ∈ Q(U)`. It lifts locally, since
`I → Q` is an epimorphism of sheaves and hence locally surjective. Refine the cover. The
differences of the local lifts form a Čech 1-cocycle of `F`; it is a coboundary, so the lifts
can be corrected to agree on overlaps. They then glue in `I`, and the glued section maps to `q`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite Abelian TopologicalSpace Limits

variable {X : TopCat.{u}}

/-- Restriction of sections of an abelian sheaf on `X`. -/
def sres (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {W W' : Opens X} (h : W' ≤ W) :
    F.val.obj (op W) →+ F.val.obj (op W') :=
  (F.val.map (homOfLE h).op).hom

@[simp] lemma sres_sres (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {W W' W'' : Opens X} (h : W' ≤ W)
    (h' : W'' ≤ W') (s : F.val.obj (op W)) : sres F h' (sres F h s) = sres F (h'.trans h) s := by
  simp only [sres, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] lemma sres_refl (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {W : Opens X} (h : W ≤ W)
    (s : F.val.obj (op W)) : sres F h s = s := by
  simp only [sres]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, F.val.map_id]
  rfl

lemma sres_naturality {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) {W W' : Opens X}
    (h : W' ≤ W) (s : F.val.obj (op W)) :
    φ.val.app (op W') (sres F h s) = sres G h (φ.val.app (op W) s) :=
  ConcreteCategory.congr_hom (φ.val.naturality (homOfLE h).op) s

lemma triple_le₁₂ {κ : Type*} (W : κ → Opens X) (i j k : κ) :
    W i ⊓ W j ⊓ W k ≤ W i ⊓ W j := inf_le_left
lemma triple_le₂₃ {κ : Type*} (W : κ → Opens X) (i j k : κ) :
    W i ⊓ W j ⊓ W k ≤ W j ⊓ W k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
lemma triple_le₁₃ {κ : Type*} (W : κ → Opens X) (i j k : κ) :
    W i ⊓ W j ⊓ W k ≤ W i ⊓ W k := le_inf (inf_le_left.trans inf_le_left) inf_le_right

/-- Every Čech 1-cocycle of `F` on the family `W` is a coboundary. A cocycle is
`c_{ij} ∈ F(W_i ∩ W_j)` with `c_{ij} + c_{jk} = c_{ik}` on triple overlaps; it is a coboundary if
`c_{ij} = b_j - b_i` for some `b_i ∈ F(W_i)`. -/
def CechH1Trivial (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {κ : Type u} (W : κ → Opens X) : Prop :=
  ∀ c : ∀ i j, F.val.obj (op (W i ⊓ W j)),
    (∀ i j k, sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k)) →
    ∃ b : ∀ i, F.val.obj (op (W i)), ∀ i j,
      c i j = sres F inf_le_right (b j) - sres F inf_le_left (b i)

/-- Every open cover of `U` (given by a property `P` of opens that covers `U`) can be refined by
a cover of `U` on which the first Čech cohomology of `F` vanishes. -/
def CechRefinable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : Opens X) : Prop :=
  ∀ P : Opens X → Prop, (∀ x ∈ U, ∃ V, V ≤ U ∧ P V ∧ x ∈ V) →
    ∃ (κ : Type u) (W : κ → Opens X), (∀ k, W k ≤ U ∧ ∃ V, P V ∧ W k ≤ V) ∧
      (∀ x ∈ U, ∃ k, x ∈ W k) ∧ CechH1Trivial F W

section ShortExact

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
include hS

lemma sections_f_injective (W : Opens X) : Function.Injective (S.f.val.app (op W)) := by
  have := hS.mono_f
  have : Mono ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)).map S.f) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

lemma sections_exact (W : Opens X) (x : S.X₂.val.obj (op W))
    (hx : S.g.val.app (op W) x = 0) : ∃ y, S.f.val.app (op W) y = x := by
  have h := hS.exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)) hS.mono_f inferInstance
  rw [ShortComplex.ab_exact_iff] at h
  exact h x hx

lemma locally_liftable (U : Opens X) (q : S.X₃.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ V, V ≤ U ∧ (∃ hV : V ≤ U, ∃ p, S.g.val.app (op V) p = sres S.X₃ hV q) ∧ x ∈ V := by
  have hls : Sheaf.IsLocallySurjective S.g :=
    (Sheaf.isLocallySurjective_iff_epi' _ (φ := S.g)).2 hS.epi_g
  obtain ⟨V, i, ⟨p, hp⟩, hxV⟩ := hls.imageSieve_mem q x hx
  exact ⟨V, i.le, ⟨i.le, p, hp⟩, hxV⟩

/-- **Local Čech condition ⇒ surjectivity on sections.** -/
theorem sections_g_surjective_of_cechRefinable (U : Opens X) (hF : CechRefinable S.X₁ U) :
    Function.Surjective (S.g.val.app (op U)) := by
  intro q
  obtain ⟨κ, W, hW, hcov, hcech⟩ := hF _ (locally_liftable hS U q)
  choose hWU V hV hWV using hW
  choose hVU p hp using hV
  -- local lifts on the refined cover
  obtain ⟨y, hy⟩ : ∃ y : ∀ k, S.X₂.val.obj (op (W k)),
      ∀ k, S.g.val.app (op (W k)) (y k) = sres S.X₃ (hWU k) q :=
    ⟨fun k => sres S.X₂ (hWV k) (p k), fun k => by rw [sres_naturality, hp, sres_sres]⟩
  -- differences lie in `F`
  have hd : ∀ k l, S.g.val.app _ (sres S.X₂ inf_le_right (y l) - sres S.X₂ inf_le_left (y k)) =
      0 := by
    intro k l
    rw [map_sub, sres_naturality, sres_naturality, hy, hy, sres_sres, sres_sres, sub_self]
  choose c hc using fun k l => sections_exact hS _ _ (hd k l)
  -- `c` is a cocycle
  have hcoc : ∀ i j k, sres S.X₁ (triple_le₁₂ W i j k) (c i j) +
      sres S.X₁ (triple_le₂₃ W i j k) (c j k) = sres S.X₁ (triple_le₁₃ W i j k) (c i k) := by
    intro i j k
    apply sections_f_injective hS
    rw [map_add, sres_naturality, sres_naturality, sres_naturality, hc, hc, hc]
    simp only [map_sub, sres_sres]
    abel
  obtain ⟨b, hb⟩ := hcech c hcoc
  -- corrected lifts agree on overlaps
  obtain ⟨z, hz_def⟩ : ∃ z : ∀ k, S.X₂.val.obj (op (W k)),
      ∀ k, z k = y k - S.f.val.app _ (b k) := ⟨_, fun _ => rfl⟩
  have hz : ∀ k l, sres S.X₂ inf_le_left (z k) = sres S.X₂ inf_le_right (z l) := by
    intro k l
    have h1 := congrArg (S.f.val.app (op (W k ⊓ W l))) (hb k l)
    rw [hc, map_sub, sres_naturality, sres_naturality] at h1
    simp only [hz_def, map_sub]
    rw [← sub_eq_zero]
    rw [show sres S.X₂ inf_le_left (y k) - sres S.X₂ inf_le_left (S.f.val.app _ (b k)) -
        (sres S.X₂ inf_le_right (y l) - sres S.X₂ inf_le_right (S.f.val.app _ (b l))) =
        (sres S.X₂ inf_le_right (S.f.val.app _ (b l)) -
          sres S.X₂ inf_le_left (S.f.val.app _ (b k))) -
        (sres S.X₂ inf_le_right (y l) - sres S.X₂ inf_le_left (y k)) by abel, ← h1, sub_self]
  have hcover : U ≤ iSup W := fun x hx => by
    obtain ⟨k, hk⟩ := hcov x hx
    exact Opens.mem_iSup.2 ⟨k, hk⟩
  obtain ⟨s, hs, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from S.X₂).existsUnique_gluing' W U (fun k => homOfLE (hWU k)) hcover z
    (fun k l => hz k l)
  refine ⟨s, (show TopCat.Sheaf AddCommGrpCat.{u} X from S.X₃).eq_of_locally_eq' W U (fun k => homOfLE (hWU k)) hcover _ _ fun k => ?_⟩
  change sres S.X₃ (hWU k) (S.g.val.app (op U) s) = sres S.X₃ (hWU k) q
  rw [← sres_naturality]
  change S.g.val.app _ (S.X₂.val.map (homOfLE (hWU k)).op s) = _
  rw [hs k, hz_def]
  simp only [map_sub, hy]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Sheaf.comp_val, S.zero]
  simp
  rfl

end ShortExact

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **(Round 3B) Local Čech condition ⇒ `H¹(U, F) = 0`**, for Mathlib's derived-functor sheaf
cohomology. -/
theorem H1_subsingleton_of_cechRefinable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : Opens X)
    (hF : CechRefinable F U) : Subsingleton (F.H' 1 U) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  exact H1_subsingleton_of_surjective hS U (sections_g_surjective_of_cechRefinable hS U hF)

end ArithCoh.SheafCoh
