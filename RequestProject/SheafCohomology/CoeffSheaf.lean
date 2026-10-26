module

public import RequestProject.SheafCohomology.MayerVietorisNaturality
public import RequestProject.SheafCohomology.CechCriterion
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Coefficient sheaves `Hom_R(N, A)` and their cohomology

Let `A` be an abelian sheaf on a topological space `X`, equipped with an action of a commutative
ring `R` by sheaf endomorphisms (`SheafRAction R A`, e.g. `O(n)` on `ℙ¹_R` with `r` acting as
multiplication by the constant function `r`).  For an `R`-module `N` we construct the actual sheaf

  `coeffSheaf ρ N : W ↦ Hom_R(N, A(W))`

(sections: additive maps `φ : N → A(W)` with `φ(r ν) = r · φ(ν)`; restriction is
post-composition).  The sheaf axiom is **proved** from the sheaf axiom of `A`
(`coeffPresheaf_isSheaf`).  For `N = M^∨ = Hom_R(M, R)` with `M` finite projective, the sections
`Hom_R(M^∨, A(W))` are canonically `A(W) ⊗_R M` (see `homDualTensorEquiv`), so this is the
coefficient sheaf `A ⊗_R M`.

**Cohomology.** For `N` finite projective, `coeffSheaf_H'_equiv` gives, in *every* degree `q` and
over every open `W`,

  `H^q(W, Hom_R(N, A)) ≃+ Hom_R(N, H^q(W, A))`,

where `H^q` is Mathlib's derived-functor sheaf cohomology and `R` acts on `H^q(W, A)` by
functoriality.  The proof is formal and uses no flat base change: choosing a dual basis
`ν = ∑ λ_k(ν) n_k` of `N`, the evaluations `ev_{n_k} : Hom_R(N, A) → A` and the coordinate maps
`c_{λ_k} : A → Hom_R(N, A)` satisfy `∑ ev_{n_k} ≫ c_{λ_k} = 𝟙` and `c_λ ≫ ev_ν = λ(ν)`, so
`Hom_R(N, A)` is an `R`-linear retract of `A^k` in the sense needed by the additive functor
`H^q(W, -)`.
-/

@[expose] public section

noncomputable section

universe u v

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace Limits

variable {X : TopCat.{u}}

/-- An action of a commutative ring `R` on an abelian sheaf `A` by sheaf endomorphisms. -/
structure SheafRAction (R : Type v) [CommRing R]
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) where
  /-- The endomorphism by which `r` acts. -/
  act : R → (A ⟶ A)
  act_one : act 1 = 𝟙 A
  act_mul : ∀ r s, act (r * s) = act s ≫ act r
  act_add : ∀ r s, act (r + s) = act r + act s

namespace SheafRAction

variable {R : Type v} [CommRing R] {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A)

/-- The action of `r` on sections over `W`. -/
def smul (W : Opens X) (r : R) : A.val.obj (op W) →+ A.val.obj (op W) :=
  ((ρ.act r).val.app (op W)).hom

lemma smul_apply (W : Opens X) (r : R) (x : A.val.obj (op W)) :
    ρ.smul W r x = (ρ.act r).val.app (op W) x := rfl

lemma act_zero : ρ.act 0 = 0 := by
  have h := ρ.act_add 0 0
  rw [add_zero] at h
  have : ρ.act 0 + ρ.act 0 - ρ.act 0 = ρ.act 0 - ρ.act 0 := by rw [← h]
  simpa using this

lemma smul_one (W : Opens X) (x : A.val.obj (op W)) : ρ.smul W 1 x = x := by
  rw [smul_apply, ρ.act_one]; rfl

lemma smul_mul (W : Opens X) (r s : R) (x : A.val.obj (op W)) :
    ρ.smul W (r * s) x = ρ.smul W r (ρ.smul W s x) := by
  rw [smul_apply, ρ.act_mul]; rfl

lemma smul_add (W : Opens X) (r s : R) (x : A.val.obj (op W)) :
    ρ.smul W (r + s) x = ρ.smul W r x + ρ.smul W s x := by
  rw [smul_apply, ρ.act_add]; rfl

lemma smul_zero' (W : Opens X) (x : A.val.obj (op W)) : ρ.smul W 0 x = 0 := by
  rw [smul_apply, ρ.act_zero]; rfl

lemma smul_naturality {W W' : Opens X} (h : W' ≤ W) (r : R) (x : A.val.obj (op W)) :
    ρ.smul W' r (sres A h x) = sres A h (ρ.smul W r x) :=
  sres_naturality (ρ.act r) h x

end SheafRAction

/-! ### The coefficient sheaf `Hom_R(N, A)` -/

variable {R : Type v} [CommRing R] {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A) (N : Type u) [AddCommGroup N] [Module R N]

/-- Sections of `Hom_R(N, A)` over `W`: additive maps `φ : N → A(W)` with `φ(r ν) = r · φ(ν)`. -/
def coeffSub (W : Opens X) : AddSubgroup (N →+ A.val.obj (op W)) where
  carrier := {φ | ∀ (r : R) (ν : N), φ (r • ν) = ρ.smul W r (φ ν)}
  add_mem' {φ ψ} hφ hψ r ν := by
    simp only [AddMonoidHom.add_apply, hφ r ν, hψ r ν, map_add]
  zero_mem' r ν := by simp
  neg_mem' {φ} hφ r ν := by simp only [AddMonoidHom.neg_apply, hφ r ν, map_neg]

variable {ρ N} in
lemma coeffSub_smul {W : Opens X} (φ : coeffSub ρ N W) (r : R) (ν : N) :
    φ.1 (r • ν) = ρ.smul W r (φ.1 ν) := φ.2 r ν

/-- Restriction of sections of `Hom_R(N, A)`: post-composition with the restriction of `A`. -/
def coeffRes {W W' : Opens X} (h : W' ≤ W) : coeffSub ρ N W →+ coeffSub ρ N W' where
  toFun φ := ⟨(sres A h).comp φ.1, fun r ν => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, coeffSub_smul,
      ρ.smul_naturality]⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext fun _ => by simp)
  map_add' x y := Subtype.ext (AddMonoidHom.ext fun ν => by simp)

@[simp] lemma coeffRes_apply {W W' : Opens X} (h : W' ≤ W) (φ : coeffSub ρ N W) (ν : N) :
    (coeffRes ρ N h φ).1 ν = sres A h (φ.1 ν) := rfl

/-- The presheaf `W ↦ Hom_R(N, A(W))`. -/
def coeffPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj W := AddCommGrpCat.of (coeffSub ρ N W.unop)
  map i := AddCommGrpCat.ofHom (coeffRes ρ N i.unop.le)
  map_id W := by
    ext φ ν
    exact sres_refl A _ (φ.1 ν)
  map_comp i j := by
    ext φ ν
    exact (sres_sres A _ _ (φ.1 ν)).symm

lemma coeffPresheaf_map_apply {W W' : (Opens X)ᵒᵖ} (i : W ⟶ W') (φ : coeffSub ρ N W.unop) :
    (coeffPresheaf ρ N).map i φ = coeffRes ρ N i.unop.le φ := rfl

/-- **The sheaf axiom** for `Hom_R(N, A)`, proved from the sheaf axiom for `A`: sections are
glued pointwise in `ν ∈ N`, and additivity and `R`-linearity of the glued map follow from
uniqueness of gluings. -/
theorem coeffPresheaf_isSheaf : (coeffPresheaf ρ N).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι Ws sf hcompat
  let AS : TopCat.Sheaf AddCommGrpCat.{u} X := A
  have hc : ∀ ν : N, TopCat.Presheaf.IsCompatible AS.1 Ws (fun i => (sf i).1 ν) := by
    intro ν i j
    have := congrArg (fun φ : coeffSub ρ N _ => φ.1 ν) (hcompat i j)
    exact this
  choose g hg hgu using fun ν => AS.existsUnique_gluing Ws (fun i => (sf i).1 ν) (hc ν)
  have hgl : ∀ ν i, sres A (le_iSup Ws i) (g ν) = (sf i).1 ν := fun ν i => hg ν i
  have uniq : ∀ (ν : N) (t : A.val.obj (op (iSup Ws))),
      (∀ i, sres A (le_iSup Ws i) t = (sf i).1 ν) → t = g ν :=
    fun ν t ht => hgu ν t ht
  let G : N →+ A.val.obj (op (iSup Ws)) :=
    { toFun := g
      map_zero' := (uniq 0 0 fun i => by rw [map_zero, map_zero]).symm
      map_add' := fun ν μ => (uniq (ν + μ) (g ν + g μ) fun i => by
        rw [map_add, hgl, hgl, map_add]).symm }
  have hG : G ∈ coeffSub ρ N (iSup Ws) := fun r ν =>
    (uniq (r • ν) (ρ.smul _ r (g ν)) fun i => by
      rw [← ρ.smul_naturality, hgl, coeffSub_smul]).symm
  refine ⟨⟨G, hG⟩, fun i => ?_, fun t ht => ?_⟩
  · apply Subtype.ext
    ext ν
    exact hgl ν i
  · apply Subtype.ext
    ext ν
    exact uniq ν _ fun i => congrArg (fun φ : coeffSub ρ N _ => φ.1 ν) (ht i)

/-- **The coefficient sheaf `Hom_R(N, A)`**, an actual abelian sheaf on `X`. -/
def coeffSheaf : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨coeffPresheaf ρ N, coeffPresheaf_isSheaf ρ N⟩

@[simp] lemma coeffSheaf_obj (W : Opens X) :
    ((coeffSheaf ρ N).val.obj (op W) : Type u) = coeffSub ρ N W := rfl

lemma coeffSheaf_sres {W W' : Opens X} (h : W' ≤ W) (φ : coeffSub ρ N W) :
    sres (coeffSheaf ρ N) h φ = coeffRes ρ N h φ := rfl

/-! ### Evaluation and coordinate morphisms -/

/-- Evaluation at `ν ∈ N`, `ev_ν : Hom_R(N, A) ⟶ A`. -/
def evalHom (ν : N) : coeffSheaf ρ N ⟶ A :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom
        { toFun := fun φ : coeffSub ρ N W.unop => φ.1 ν
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext φ; rfl }⟩

@[simp] lemma evalHom_app (ν : N) (W : Opens X) (φ : coeffSub ρ N W) :
    (evalHom ρ N ν).val.app (op W) φ = φ.1 ν := rfl

/-- The coordinate map on sections, `x ↦ (ν ↦ λ(ν) · x)`. -/
def coordSecFun (l : N →ₗ[R] R) (W : Opens X) (x : A.val.obj (op W)) : coeffSub ρ N W :=
  ⟨{ toFun := fun ν => ρ.smul W (l ν) x
     map_zero' := by rw [map_zero, ρ.smul_zero']
     map_add' := fun ν μ => by rw [map_add, ρ.smul_add] },
    fun r ν => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, smul_eq_mul, ρ.smul_mul]⟩

@[simp] lemma coordSecFun_apply (l : N →ₗ[R] R) (W : Opens X) (x : A.val.obj (op W)) (ν : N) :
    (coordSecFun ρ N l W x).1 ν = ρ.smul W (l ν) x := rfl

/-- The coordinate map on sections as a homomorphism. -/
def coordSec (l : N →ₗ[R] R) (W : Opens X) : A.val.obj (op W) →+ coeffSub ρ N W where
  toFun := coordSecFun ρ N l W
  map_zero' := Subtype.ext (AddMonoidHom.ext fun ν => by
    simp only [coordSecFun_apply, map_zero]; rfl)
  map_add' x y := Subtype.ext (AddMonoidHom.ext fun ν => by
    simp only [coordSecFun_apply, map_add]; rfl)

/-- The coordinate morphism `c_λ : A ⟶ Hom_R(N, A)`, `x ↦ (ν ↦ λ(ν) · x)`, for `λ ∈ Hom_R(N, R)`. -/
def coordHom (l : N →ₗ[R] R) : A ⟶ coeffSheaf ρ N :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom (coordSec ρ N l W.unop)
     naturality := fun {W W'} i => by
        ext x
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro ν
        exact ρ.smul_naturality i.unop.le (l ν) x }⟩

@[simp] lemma coordHom_app (l : N →ₗ[R] R) (W : Opens X) (x : A.val.obj (op W)) (ν : N) :
    ((coordHom ρ N l).val.app (op W) x : coeffSub ρ N W).1 ν = ρ.smul W (l ν) x := rfl

/-- `c_λ ≫ ev_ν = λ(ν) · (-)`. -/
lemma coordHom_comp_evalHom (l : N →ₗ[R] R) (ν : N) :
    coordHom ρ N l ≫ evalHom ρ N ν = ρ.act (l ν) := by
  apply Sheaf.hom_ext
  ext W x
  rfl

/-- `ev_ν ≫ (r · -) = ev_{r ν}`. -/
lemma evalHom_comp_act (ν : N) (r : R) :
    evalHom ρ N ν ≫ ρ.act r = evalHom ρ N (r • ν) := by
  apply Sheaf.hom_ext
  ext W φ
  exact (coeffSub_smul φ r ν).symm

lemma evalHom_add (ν μ : N) : evalHom ρ N (ν + μ) = evalHom ρ N ν + evalHom ρ N μ := by
  apply Sheaf.hom_ext
  ext W φ
  exact map_add φ.1 ν μ

lemma evalHom_zero : evalHom ρ N 0 = 0 := by
  apply Sheaf.hom_ext
  ext W φ
  exact map_zero φ.1

omit [Module R N] in
lemma sheafHom_sum_app {P Q : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → (P ⟶ Q)) (W : (Opens X)ᵒᵖ) (x : P.val.obj W) :
    (∑ i ∈ s, f i).val.app W x = ∑ i ∈ s, (f i).val.app W x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- **Dual-basis decomposition of the identity**: if `ν = ∑ λ_k(ν) n_k` for all `ν`, then
`∑_k ev_{n_k} ≫ c_{λ_k} = 𝟙`. -/
lemma sum_evalHom_coordHom {k : ℕ} (n : Fin k → N) (l : Fin k → N →ₗ[R] R)
    (hnl : ∀ ν, ∑ i, l i ν • n i = ν) :
    ∑ i, evalHom ρ N (n i) ≫ coordHom ρ N (l i) = 𝟙 (coeffSheaf ρ N) := by
  apply Sheaf.hom_ext
  ext W φ
  rw [sheafHom_sum_app]
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro ν
  rw [AddSubgroup.val_finset_sum, AddMonoidHom.finset_sum_apply]
  change ∑ i, ρ.smul W.unop (l i ν) (φ.1 (n i)) = φ.1 ν
  simp_rw [← coeffSub_smul φ]
  rw [← map_sum, hnl]

/-! ### Cohomology of `Hom_R(N, A)` -/

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

lemma H'map_sum {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → (F ⟶ G)) (q : ℕ) (W : Opens X) (x : F.H' q W) :
    H'map (∑ i ∈ s, f i) q W x = ∑ i ∈ s, H'map (f i) q W x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H'map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H'map_add, ih]

/-- `R`-linear maps `N → H^q(W, A)`, where `r` acts on `H^q(W, A)` by functoriality. -/
def homRH (q : ℕ) (W : Opens X) : AddSubgroup (N →+ A.H' q W) where
  carrier := {ψ | ∀ (r : R) (ν : N), ψ (r • ν) = H'map (ρ.act r) q W (ψ ν)}
  add_mem' {φ ψ} hφ hψ r ν := by
    simp only [AddMonoidHom.add_apply, hφ r ν, hψ r ν, map_add]
  zero_mem' r ν := by simp
  neg_mem' {φ} hφ r ν := by simp only [AddMonoidHom.neg_apply, hφ r ν, map_neg]

/-- The function underlying the comparison map, `ν ↦ (ev_ν)_* x`. -/
def coeffH'Fun (q : ℕ) (W : Opens X) (x : (coeffSheaf ρ N).H' q W) : N →+ A.H' q W where
  toFun ν := H'map (evalHom ρ N ν) q W x
  map_zero' := by rw [evalHom_zero, H'map_zero]
  map_add' ν μ := by rw [evalHom_add, H'map_add]

lemma coeffH'Fun_mem (q : ℕ) (W : Opens X) (x : (coeffSheaf ρ N).H' q W) :
    coeffH'Fun ρ N q W x ∈ homRH ρ N q W := fun r ν => by
  change H'map (evalHom ρ N (r • ν)) q W x = H'map (ρ.act r) q W (H'map (evalHom ρ N ν) q W x)
  rw [← H'map_comp, evalHom_comp_act]

/-- The comparison map `Θ : H^q(W, Hom_R(N, A)) → Hom_R(N, H^q(W, A))`,
`Θ(x)(ν) = (ev_ν)_* x`. -/
def coeffH'Hom (q : ℕ) (W : Opens X) : (coeffSheaf ρ N).H' q W →+ homRH ρ N q W where
  toFun x := ⟨coeffH'Fun ρ N q W x, coeffH'Fun_mem ρ N q W x⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext fun ν => map_zero (H'map (evalHom ρ N ν) q W))
  map_add' x y := Subtype.ext (AddMonoidHom.ext fun ν => map_add (H'map (evalHom ρ N ν) q W) x y)

lemma coeffH'Hom_apply (q : ℕ) (W : Opens X) (x : (coeffSheaf ρ N).H' q W) (ν : N) :
    (coeffH'Hom ρ N q W x).1 ν = H'map (evalHom ρ N ν) q W x := rfl

/-- Existence of a finite dual basis for a finite projective module. -/
theorem exists_dualBasis [Module.Finite R N] [Module.Projective R N] :
    ∃ (k : ℕ) (n : Fin k → N) (l : Fin k → N →ₗ[R] R), ∀ ν, ∑ i, l i ν • n i = ν := by
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R N
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨k, fun i => π (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ s, fun ν => ?_⟩
  have : ∑ i, (s ν) i • (Pi.single i (1 : R) : Fin k → R) = s ν := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ i, (LinearMap.proj i ∘ₗ s) ν • π (Pi.single i 1)
      = π (∑ i, (s ν) i • (Pi.single i (1 : R) : Fin k → R)) := by
        simp [map_sum, map_smul]
    _ = ν := by rw [this]; exact congrArg (fun g => g ν) hs

/-- **Cohomology of the coefficient sheaf.** For `N` finite projective over `R`, every degree
`q` and every open `W`, the comparison map `Θ` is an isomorphism

  `H^q(W, Hom_R(N, A)) ≃+ Hom_R(N, H^q(W, A))`. -/
theorem coeffH'Hom_bijective [Module.Finite R N] [Module.Projective R N] (q : ℕ) (W : Opens X) :
    Function.Bijective (coeffH'Hom ρ N q W) := by
  obtain ⟨k, n, l, hnl⟩ := exists_dualBasis (R := R) N
  let Ψ : homRH ρ N q W → (coeffSheaf ρ N).H' q W :=
    fun ψ => ∑ i, H'map (coordHom ρ N (l i)) q W (ψ.1 (n i))
  have left : ∀ x, Ψ (coeffH'Hom ρ N q W x) = x := fun x => by
    change ∑ i, H'map (coordHom ρ N (l i)) q W (H'map (evalHom ρ N (n i)) q W x) = x
    simp_rw [← H'map_comp]
    rw [← H'map_sum, sum_evalHom_coordHom ρ N n l hnl, H'map_id]
  have right : ∀ ψ, coeffH'Hom ρ N q W (Ψ ψ) = ψ := fun ψ => by
    apply Subtype.ext
    ext ν
    change H'map (evalHom ρ N ν) q W (Ψ ψ) = ψ.1 ν
    simp only [Ψ, map_sum]
    have h2 : ∀ (r : R) (μ : N), H'map (ρ.act r) q W (ψ.1 μ) = ψ.1 (r • μ) :=
      fun r μ => (ψ.2 r μ).symm
    simp_rw [← H'map_comp, coordHom_comp_evalHom, h2]
    rw [← map_sum, hnl]
  exact ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩

/-- **The cohomology isomorphism** `H^q(W, Hom_R(N, A)) ≃+ Hom_R(N, H^q(W, A))` for `N` finite
projective (all `q`, all opens `W`). -/
def coeffH'Equiv [Module.Finite R N] [Module.Projective R N] (q : ℕ) (W : Opens X) :
    (coeffSheaf ρ N).H' q W ≃+ homRH ρ N q W :=
  AddEquiv.ofBijective (coeffH'Hom ρ N q W) (coeffH'Hom_bijective ρ N q W)

lemma coeffH'Equiv_apply [Module.Finite R N] [Module.Projective R N] (q : ℕ) (W : Opens X)
    (x : (coeffSheaf ρ N).H' q W) (ν : N) :
    (coeffH'Equiv ρ N q W x).1 ν = H'map (evalHom ρ N ν) q W x := rfl

/-- **Vanishing is inherited**: if `H^q(W, A) = 0` then `H^q(W, Hom_R(N, A)) = 0`, for `N` finite
projective. -/
theorem coeffSheaf_H'_subsingleton [Module.Finite R N] [Module.Projective R N] (q : ℕ)
    (W : Opens X) (h : Subsingleton (A.H' q W)) : Subsingleton ((coeffSheaf ρ N).H' q W) := by
  refine ⟨fun x y => (coeffH'Hom_bijective ρ N q W).1 (Subtype.ext (AddMonoidHom.ext fun ν => ?_))⟩
  exact Subsingleton.elim _ _

end ArithCoh.SheafCoh

/-! ### `Hom_R(M^∨, H) ≃ H ⊗_R M` for finite projective `M` -/

namespace ArithCoh

open TensorProduct

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  (H : Type*) [AddCommGroup H] [Module R H]

/-- The canonical map `H ⊗_R M → Hom_R(M^∨, H)`, `h ⊗ m ↦ (φ ↦ φ(m) h)`. -/
def tensorToHomDual : H ⊗[R] M →ₗ[R] (Module.Dual R M →ₗ[R] H) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun h m => (Module.Dual.eval R M m).smulRight h)
    (fun h h' m => by ext φ; simp [smul_add])
    (fun r h m => by ext φ; simp [smul_comm r])
    (fun h m m' => by ext φ; simp [add_smul])
    (fun r h m => by ext φ; simp [mul_smul]))

@[simp] lemma tensorToHomDual_tmul (h : H) (m : M) (φ : Module.Dual R M) :
    tensorToHomDual R M H (h ⊗ₜ m) φ = φ m • h := rfl

/-- The canonical map `H ⊗_R M → Hom_R(M^∨, H)` is bijective for `M` finite projective. -/
theorem tensorToHomDual_bijective [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (tensorToHomDual R M H) := by
  obtain ⟨k, n, l, hnl⟩ := SheafCoh.exists_dualBasis (R := R) M
  let inv : (Module.Dual R M →ₗ[R] H) →ₗ[R] H ⊗[R] M :=
    { toFun := fun ψ => ∑ i, ψ (l i) ⊗ₜ n i
      map_add' := fun ψ ψ' => by simp [Finset.sum_add_distrib, TensorProduct.add_tmul]
      map_smul' := fun r ψ => by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hφ : ∀ φ : Module.Dual R M, ∑ i, φ (n i) • l i = φ := fun φ => by
    ext m
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [← hnl m]
    simp [map_sum, mul_comm]
  have left : ∀ t, inv (tensorToHomDual R M H t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul h m =>
      change ∑ i, (l i m • h) ⊗ₜ n i = h ⊗ₜ m
      simp_rw [TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum, hnl]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have right : ∀ ψ, tensorToHomDual R M H (inv ψ) = ψ := fun ψ => by
    ext φ
    change (tensorToHomDual R M H) (∑ i, ψ (l i) ⊗ₜ n i) φ = ψ φ
    rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    simp only [tensorToHomDual_tmul]
    simp_rw [← map_smul]
    rw [← map_sum, hφ]
  exact ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩

/-- **`H ⊗_R M ≃ₗ[R] Hom_R(M^∨, H)`** for `M` finite projective (canonical map). -/
def homDualTensorEquiv [Module.Finite R M] [Module.Projective R M] :
    H ⊗[R] M ≃ₗ[R] (Module.Dual R M →ₗ[R] H) :=
  LinearEquiv.ofBijective (tensorToHomDual R M H) (tensorToHomDual_bijective R M H)

end ArithCoh
