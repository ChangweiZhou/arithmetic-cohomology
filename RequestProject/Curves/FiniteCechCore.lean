module

public import RequestProject.Curves.H1CokerCore
public import RequestProject.SheafCohomology.FlasqueCore

/-!
# Round 4C (C5): the Čech complex of a finite cover computes sheaf `H⁰` and `H¹`

Let `F` be an abelian sheaf on a topological space `X`, `U` an open and `W : κ → Opens X` a
**finite** family of opens with `W i ≤ U` and `U ≤ ⨆ W i`.  We build the actual Čech cochain groups

  `C⁰ = ∏ᵢ F(Wᵢ)`,  `C¹ = ∏ᵢⱼ F(Wᵢ ∩ Wⱼ)`,  `C² = ∏ᵢⱼₖ F(Wᵢ ∩ Wⱼ ∩ Wₖ)`,

with the alternating differentials `(δ⁰b)ᵢⱼ = bⱼ - bᵢ`, `(δ¹c)ᵢⱼₖ = cᵢⱼ + cⱼₖ - cᵢₖ` (all
restricted), prove `δ¹ ∘ δ⁰ = 0`, and set `Ž¹ = ker δ¹`, `Ȟ⁰ = ker δ⁰`, `Ȟ¹ = Ž¹ ⧸ im δ⁰`.

Main results (Route A of the round, degrees 0 and 1):

* `cechH0_equiv_sections : F(U) ≃+ Ȟ⁰` (sheaf axiom) and `cechH0_equiv_sheafH0 : H⁰(U,F) ≃+ Ȟ⁰`;
* `cechH1_equiv_sheafH1`: **if `H¹(Wᵢ, F) = 0` for every `i`, then `Ȟ¹ ≃+ H¹(U, F)`.**

`H⁰`, `H¹` are Mathlib's derived-functor sheaf cohomology `Sheaf.H'`.  The proof is not
circular: embed `F` into an injective sheaf `I` with quotient `Q`; then
`H¹(U,F) = Q(U)/im I(U)` (`H1_equiv_coker_sections`).  A Čech cocycle of `F` becomes a coboundary
in the flasque sheaf `I` (`cechH1Trivial_of_injective`); the images in `Q` of the cobounding
sections glue to a section of `Q` over `U`.  This gives the map `Ȟ¹ → Q(U)/im I(U)`, which is shown
to be bijective using the hypothesis `H¹(Wᵢ, F) = 0` (local liftability `I(Wᵢ) → Q(Wᵢ)`).

Only the vanishing of `H¹` on the members `Wᵢ` is needed; nothing is assumed about intersections.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace Limits Abelian

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {κ : Type u} (W : κ → Opens X)

/-! ### The Čech cochain groups and differentials -/

/-- Čech `0`-cochains `∏ᵢ F(Wᵢ)`. -/
abbrev CechC0 : Type u := ∀ i, F.val.obj (op (W i))
/-- Čech `1`-cochains `∏ᵢⱼ F(Wᵢ ∩ Wⱼ)` (all ordered pairs). -/
abbrev CechC1 : Type u := ∀ i j, F.val.obj (op (W i ⊓ W j))
/-- Čech `2`-cochains `∏ᵢⱼₖ F(Wᵢ ∩ Wⱼ ∩ Wₖ)` (all ordered triples). -/
abbrev CechC2 : Type u := ∀ i j k, F.val.obj (op (W i ⊓ W j ⊓ W k))

/-- The Čech differential `δ⁰ : C⁰ → C¹`, `(δ⁰b)ᵢⱼ = bⱼ|ᵢⱼ - bᵢ|ᵢⱼ`. -/
def cechD0 : CechC0 F W →+ CechC1 F W where
  toFun b i j := sres F inf_le_right (b j) - sres F inf_le_left (b i)
  map_zero' := by ext; simp
  map_add' a b := by ext i j; simp only [Pi.add_apply, map_add]; abel

/-- The Čech differential `δ¹ : C¹ → C²`, `(δ¹c)ᵢⱼₖ = cᵢⱼ + cⱼₖ - cᵢₖ` (restricted). -/
def cechD1 : CechC1 F W →+ CechC2 F W where
  toFun c i j k := sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) -
    sres F (triple_le₁₃ W i j k) (c i k)
  map_zero' := by ext; simp
  map_add' a b := by ext i j k; simp only [Pi.add_apply, map_add]; abel

variable {F W}

@[simp] lemma cechD0_apply (b : CechC0 F W) (i j : κ) :
    cechD0 F W b i j = sres F inf_le_right (b j) - sres F inf_le_left (b i) := rfl

@[simp] lemma cechD1_apply (c : CechC1 F W) (i j k : κ) :
    cechD1 F W c i j k = sres F (triple_le₁₂ W i j k) (c i j) +
      sres F (triple_le₂₃ W i j k) (c j k) - sres F (triple_le₁₃ W i j k) (c i k) := rfl

/-- **`δ¹ ∘ δ⁰ = 0`.** -/
theorem cechD1_cechD0 (b : CechC0 F W) : cechD1 F W (cechD0 F W b) = 0 := by
  ext i j k
  simp only [cechD1_apply, cechD0_apply, map_sub, sres_sres, Pi.zero_apply]
  abel

variable (F W)

/-- Čech `1`-cocycles `Ž¹ = ker δ¹`. -/
def cechZ1 : AddSubgroup (CechC1 F W) := (cechD1 F W).ker

/-- `δ⁰` with values in the cocycles. -/
def cechD0Z : CechC0 F W →+ cechZ1 F W :=
  (cechD0 F W).codRestrict _ (fun b => cechD1_cechD0 b)

/-- Čech `Ȟ⁰ = ker δ⁰`. -/
abbrev CechH0 : AddSubgroup (CechC0 F W) := (cechD0Z F W).ker

/-- Čech `Ȟ¹ = Ž¹ ⧸ im δ⁰`. -/
abbrev CechH1 : Type u := cechZ1 F W ⧸ (cechD0Z F W).range

variable {F W}

@[simp] lemma cechD0Z_coe (b : CechC0 F W) : (cechD0Z F W b : CechC1 F W) = cechD0 F W b := rfl

lemma mem_cechZ1 (c : CechC1 F W) : c ∈ cechZ1 F W ↔ ∀ i j k,
    sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k) := by
  simp only [cechZ1, AddMonoidHom.mem_ker, funext_iff, cechD1_apply, Pi.zero_apply, sub_eq_zero]

lemma mem_CechH0 (b : CechC0 F W) : b ∈ CechH0 F W ↔ cechD0 F W b = 0 := by
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

lemma cechD0_eq_zero_iff (b : CechC0 F W) : cechD0 F W b = 0 ↔ ∀ i j,
    sres F (inf_le_left : W i ⊓ W j ≤ W i) (b i) = sres F (inf_le_right : W i ⊓ W j ≤ W j) (b j) := by
  simp only [funext_iff, cechD0_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun i => forall_congr' fun j => eq_comm

/-! ### Gluing in sections form -/

section Gluing

variable {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)
include hWU hcov

lemma glue_sections (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (t : ∀ i, G.val.obj (op (W i)))
    (ht : ∀ i j, sres G (inf_le_left : W i ⊓ W j ≤ W i) (t i) =
      sres G (inf_le_right : W i ⊓ W j ≤ W j) (t j)) :
    ∃ s : G.val.obj (op U), ∀ i, sres G (hWU i) s = t i := by
  obtain ⟨s, hs, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from G).existsUnique_gluing' W U
    (fun k => homOfLE (hWU k)) hcov t (fun k l => ht k l)
  exact ⟨s, hs⟩

lemma eq_of_sres_eq (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (s s' : G.val.obj (op U)) (h : ∀ i, sres G (hWU i) s = sres G (hWU i) s') : s = s' :=
  (show TopCat.Sheaf AddCommGrpCat.{u} X from G).eq_of_locally_eq' W U
    (fun k => homOfLE (hWU k)) hcov s s' h

end Gluing

/-! ### `H⁰` -/

section H0

variable {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

/-- Restriction `F(U) → Ȟ⁰`. -/
def toCechH0 : F.val.obj (op U) →+ CechH0 F W where
  toFun s := ⟨fun i => sres F (hWU i) s, by
    rw [mem_CechH0]; ext i j; simp [sres_sres]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

include hcov in
theorem toCechH0_bijective : Function.Bijective (toCechH0 (F := F) hWU) := by
  constructor
  · intro s s' h
    exact eq_of_sres_eq hWU hcov F s s' fun i => congrFun (congrArg Subtype.val h) i
  · rintro ⟨b, hb⟩
    rw [mem_CechH0] at hb
    obtain ⟨s, hs⟩ := glue_sections hWU hcov F b ((cechD0_eq_zero_iff b).1 hb)
    exact ⟨s, Subtype.ext (funext hs)⟩

/-- **(C5), degree 0, sections form.** `F(U) ≃+ Ȟ⁰(W, F)`. -/
def cechH0_equiv_sections : F.val.obj (op U) ≃+ CechH0 F W :=
  AddEquiv.ofBijective (toCechH0 hWU) (toCechH0_bijective hWU hcov)

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **(C5), degree 0.** `H⁰(U, F) ≃+ Ȟ⁰(W, F)` for Mathlib's derived-functor `H⁰`. -/
def cechH0_equiv_sheafH0 : F.H' 0 U ≃+ CechH0 F W :=
  (H0AddEquiv F U).trans (cechH0_equiv_sections hWU hcov)

end H0

/-! ### Functoriality of the Čech cochains -/

section Functoriality

variable {G G' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : G ⟶ G')

/-- A morphism of sheaves acting on `0`-cochains. -/
def cechMap0 : CechC0 G W →+ CechC0 G' W where
  toFun b i := φ.val.app _ (b i)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- A morphism of sheaves acting on `1`-cochains. -/
def cechMap1 : CechC1 G W →+ CechC1 G' W where
  toFun c i j := φ.val.app _ (c i j)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp] lemma cechMap0_apply (b : CechC0 G W) (i : κ) : cechMap0 φ b i = φ.val.app _ (b i) := rfl
@[simp] lemma cechMap1_apply (c : CechC1 G W) (i j : κ) :
    cechMap1 φ c i j = φ.val.app _ (c i j) := rfl

lemma cechD0_cechMap0 (b : CechC0 G W) : cechD0 G' W (cechMap0 φ b) = cechMap1 φ (cechD0 G W b) := by
  ext i j
  simp [sres_naturality]

end Functoriality

/-! ### `H¹` via an injective presentation -/

section H1Presentation

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

/-- `(b, q)` is a lift of the Čech cochain `z` of `S.X₁` through `0 → S.X₁ → S.X₂ → S.X₃ → 0`:
`f(zᵢⱼ) = bⱼ - bᵢ` and `q|_{Wᵢ} = g(bᵢ)`. -/
def IsCechLift (z : CechC1 S.X₁ W) (b : CechC0 S.X₂ W) (q : S.X₃.val.obj (op U)) : Prop :=
  cechMap1 S.f z = cechD0 S.X₂ W b ∧ ∀ i, sres S.X₃ (hWU i) q = S.g.val.app _ (b i)

lemma g_f_apply {V : Opens X} (x : S.X₁.val.obj (op V)) : S.g.val.app _ (S.f.val.app _ x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Sheaf.comp_val, S.zero]
  rfl

lemma IsCechLift.add {z z' : CechC1 S.X₁ W} {b b' : CechC0 S.X₂ W} {q q' : S.X₃.val.obj (op U)}
    (h : IsCechLift hWU z b q) (h' : IsCechLift hWU z' b' q') :
    IsCechLift hWU (z + z') (b + b') (q + q') :=
  ⟨by rw [map_add, map_add, h.1, h'.1], fun i => by simp only [map_add, h.2, h'.2, Pi.add_apply]⟩

lemma isCechLift_zero : IsCechLift (S := S) hWU 0 0 0 :=
  ⟨by simp, fun i => by simp⟩

lemma isCechLift_cechD0 (a : CechC0 S.X₁ W) :
    IsCechLift hWU (cechD0 S.X₁ W a) (cechMap0 S.f a) 0 :=
  ⟨(cechD0_cechMap0 S.f a).symm, fun i => by simp [g_f_apply]⟩

include hcov in
/-- **Key lemma.** Lifts of cohomologous cochains give sections of `Q` over `U` differing by a
section coming from `I(U)`. -/
lemma IsCechLift.sub_mem {z z' : CechC1 S.X₁ W} {b b' : CechC0 S.X₂ W}
    {q q' : S.X₃.val.obj (op U)} (h : IsCechLift hWU z b q) (h' : IsCechLift hWU z' b' q')
    (a : CechC0 S.X₁ W) (ha : z - z' = cechD0 S.X₁ W a) :
    q - q' ∈ (sectionsG (S := S) U).range := by
  have hd : cechD0 S.X₂ W (b - b' - cechMap0 S.f a) = 0 := by
    rw [map_sub, map_sub, ← h.1, ← h'.1, cechD0_cechMap0, ← ha, map_sub, sub_self]
  obtain ⟨s, hs⟩ := glue_sections hWU hcov S.X₂ _ ((cechD0_eq_zero_iff _).1 hd)
  refine ⟨s, eq_of_sres_eq hWU hcov S.X₃ _ _ fun i => ?_⟩
  change sres S.X₃ (hWU i) (S.g.val.app _ s) = _
  rw [← sres_naturality, hs i, map_sub, h.2, h'.2]
  simp [g_f_apply]

include hcov in
lemma exists_isCechLift (z : cechZ1 S.X₁ W) [Injective S.X₂] [Finite κ] :
    ∃ b q, IsCechLift hWU (z : CechC1 S.X₁ W) b q := by
  have hz := (mem_cechZ1 _).1 z.2
  obtain ⟨b, hb⟩ := cechH1Trivial_of_injective S.X₂ W (cechMap1 S.f (z : CechC1 S.X₁ W))
    (fun i j k => by
      simp only [cechMap1_apply, ← sres_naturality, ← map_add, hz])
  have hb' : cechMap1 S.f (z : CechC1 S.X₁ W) = cechD0 S.X₂ W b := funext fun i => funext (hb i)
  obtain ⟨q, hq⟩ := glue_sections hWU hcov S.X₃ (cechMap0 S.g b) fun i j => by
    have := congrArg (cechMap1 S.g) hb'
    rw [← cechD0_cechMap0] at this
    refine ((cechD0_eq_zero_iff _).1 ?_ i j)
    rw [← this]
    ext i j
    simp [g_f_apply]
  exact ⟨b, q, hb', hq⟩

section Psi

variable [Injective S.X₂] [Finite κ]

/-- The class in `Q(U) ⧸ im I(U)` attached to a Čech `1`-cocycle of `S.X₁`. -/
def cechToCokerFun (z : cechZ1 S.X₁ W) : S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range :=
  QuotientAddGroup.mk (exists_isCechLift hWU hcov z).choose_spec.choose

lemma cechToCokerFun_eq {z : cechZ1 S.X₁ W} {b : CechC0 S.X₂ W} {q : S.X₃.val.obj (op U)}
    (h : IsCechLift hWU (z : CechC1 S.X₁ W) b q) :
    cechToCokerFun hWU hcov z = QuotientAddGroup.mk q := by
  have h' := (exists_isCechLift hWU hcov z).choose_spec.choose_spec
  refine QuotientAddGroup.eq_iff_sub_mem.2 (IsCechLift.sub_mem hWU hcov h' h 0 ?_)
  rw [sub_self, map_zero]

/-- The additive map `Ž¹ → Q(U) ⧸ im I(U)`. -/
def cechToCoker : cechZ1 S.X₁ W →+ S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range where
  toFun := cechToCokerFun hWU hcov
  map_zero' := by
    rw [cechToCokerFun_eq hWU hcov (b := 0) (q := 0) (isCechLift_zero hWU)]
    rfl
  map_add' z z' := by
    obtain ⟨b, q, h⟩ := exists_isCechLift hWU hcov z
    obtain ⟨b', q', h'⟩ := exists_isCechLift hWU hcov z'
    rw [cechToCokerFun_eq hWU hcov h, cechToCokerFun_eq hWU hcov h',
      cechToCokerFun_eq hWU hcov (z := z + z') (h.add hWU h')]
    rfl

lemma cechToCoker_cechD0Z (a : CechC0 S.X₁ W) : cechToCoker hWU hcov (cechD0Z S.X₁ W a) = 0 := by
  change cechToCokerFun hWU hcov _ = 0
  rw [cechToCokerFun_eq hWU hcov (isCechLift_cechD0 hWU a)]
  rfl

/-- The map `Ȟ¹(W, S.X₁) → Q(U) ⧸ im I(U)`. -/
def cechH1ToCoker : CechH1 S.X₁ W →+ S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range :=
  QuotientAddGroup.lift _ (cechToCoker hWU hcov) (by
    rintro _ ⟨a, rfl⟩
    exact cechToCoker_cechD0Z hWU hcov a)

include hS in
lemma cechH1ToCoker_injective : Function.Injective (cechH1ToCoker hWU hcov (S := S)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, q, h⟩ := exists_isCechLift hWU hcov z
  change cechToCokerFun hWU hcov z = 0 at hx
  rw [cechToCokerFun_eq hWU hcov h, ← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem,
    sub_zero] at hx
  obtain ⟨t, ht⟩ := hx
  have hker : ∀ i, S.g.val.app _ (b i - sres S.X₂ (hWU i) t) = 0 := fun i => by
    rw [map_sub, sres_naturality, ← h.2 i]
    change _ - sres S.X₃ (hWU i) (sectionsG U t) = 0
    rw [ht, sub_self]
  choose a ha using fun i => sections_exact hS _ _ (hker i)
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨a, Subtype.ext ?_⟩
  ext i j
  apply sections_f_injective hS
  have e := congrFun (congrFun h.1 i) j
  rw [cechMap1_apply] at e
  rw [cechD0Z_coe, e, cechD0_apply, cechD0_apply, map_sub, sres_naturality, sres_naturality,
    ha, ha, map_sub, map_sub, sres_sres, sres_sres]
  abel

include hS in
lemma cechH1ToCoker_surjective
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (hW1 : ∀ i, Subsingleton (S.X₁.H' 1 (W i))) :
    Function.Surjective (cechH1ToCoker hWU hcov (S := S)) := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  choose y hy using fun i => sections_g_surjective_of_H1_subsingleton hS (W i) (hW1 i)
    (sres S.X₃ (hWU i) q)
  have hker : ∀ i j, S.g.val.app _ (cechD0 S.X₂ W y i j) = 0 := fun i j => by
    rw [cechD0_apply, map_sub, sres_naturality, sres_naturality, hy, hy, sres_sres, sres_sres,
      sub_self]
  choose c hc using fun i j => sections_exact hS _ _ (hker i j)
  have hcz : c ∈ cechZ1 S.X₁ W := by
    rw [mem_cechZ1]
    intro i j k
    apply sections_f_injective hS
    rw [map_add, sres_naturality, sres_naturality, sres_naturality, hc, hc, hc]
    simp only [cechD0_apply, map_sub, sres_sres]
    abel
  refine ⟨QuotientAddGroup.mk ⟨c, hcz⟩, ?_⟩
  change cechToCokerFun hWU hcov ⟨c, hcz⟩ = _
  exact cechToCokerFun_eq hWU hcov ⟨funext fun i => funext fun j => hc i j, fun i => (hy i).symm⟩

end Psi

end H1Presentation

/-! ### The comparison theorem in degree 1 -/

variable [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The injective presentation `0 → F → I(F) → I(F)/F → 0` used in the comparison. -/
abbrev injPres (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)

lemma injPres_shortExact (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (injPres G).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [Finite κ] {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

/-- **(C5), degree 1: Čech `Ȟ¹` of a finite cover computes sheaf `H¹`.**  Let `W : κ → Opens X`
be a finite family of opens covering `U` (`Wᵢ ≤ U`, `U ≤ ⨆ Wᵢ`), and suppose `H¹(Wᵢ, F) = 0`
for every `i` (derived-functor cohomology).  Then `Ȟ¹(W, F) ≃+ H¹(U, F)`. -/
def cechH1_equiv_sheafH1 (hW1 : ∀ i, Subsingleton (F.H' 1 (W i))) :
    CechH1 F W ≃+ F.H' 1 U :=
  (AddEquiv.ofBijective (cechH1ToCoker (S := injPres F) hWU hcov)
    ⟨cechH1ToCoker_injective (injPres_shortExact F) hWU hcov,
      cechH1ToCoker_surjective (injPres_shortExact F) hWU hcov hW1⟩).trans
    (H1_equiv_coker_sections (injPres_shortExact F) U)

end ArithCoh.SheafCoh

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace Limits Abelian

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {κ : Type u} (W : κ → Opens X)
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [Finite κ] {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

lemma cechH1_equiv_sheafH1_apply (hW1 : ∀ i, Subsingleton (F.H' 1 (W i))) (x : CechH1 F W) :
    cechH1_equiv_sheafH1 (F := F) (W := W) hWU hcov hW1 x =
      H1_equiv_coker_sections (injPres_shortExact F) U
        (cechH1ToCoker (S := injPres F) hWU hcov x) := rfl

end ArithCoh.SheafCoh
