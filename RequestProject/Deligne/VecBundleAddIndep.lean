import RequestProject.Deligne.VecBundleSum

/-!
# Additivity of `λ` is independent of all models (§9 inputs, B4c)

For models `σ` (over `m'`, `m''`) and `τ` (over `n'`, `n''`) of a short exact sequence of
bundles, **`SES.Model.sum σ τ`** is a model of the sequence over the sum models
`m'.sum n'`, `m''.sum n''`, receiving strict maps of model sequences from `σ` (`inlHom`) and
`τ` (`inrHom`). With `add_natural` this gives **`SES.Model.add_indep`**:
`(cmp m' n' ⊗ cmp m'' n'') ∘ σ.add = τ.add ∘ cmp σ τ`, for all models of all three bundles, and
**`SES.lamAdd_eq`**: `lamAdd` is computed by any model of the sequence.

General: any nontrivial commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

namespace RR.RRBunModel

variable {R : Type u} [CommRing R] {E' E E'' : RRBunModel R} {SE : SES E' E E''}
  {m' n' : E'.Model} {m'' n'' : E''.Model}

namespace SES.Model

variable (σ : SE.Model m' m'') (τ : SE.Model n' n'')

/-- The degree-zero inclusion of the sum model sequence. -/
def sumI0 : (m'.sum n').P0 →ₗ[R] (σ.toModel.sum τ.toModel).P0 :=
  LinearMap.codRestrict _ (((σ.S.i1.prodMap τ.S.i1).prodMap SE.cech.i0) ∘ₗ
    (kerM (cech2 E'.r0 E'.r1) (m'.sumV n')).subtype) fun w => by
    have h := w.2
    have e1 := LinearMap.congr_fun σ.cu1 w.1.1.1
    have e2 := LinearMap.congr_fun τ.cu1 w.1.1.2
    have e3 := LinearMap.congr_fun SE.cech.ci w.1.2
    simp only [LinearMap.comp_apply] at e1 e2 e3
    simp only [LinearMap.mem_ker, coneOut_apply, LinearMap.coprod_apply] at h
    show σ.u1 (σ.S.i1 w.1.1.1) + τ.u1 (τ.S.i1 w.1.1.2) - cech2 E.r0 E.r1 (SE.cech.i0 w.1.2) = 0
    rw [e1, e2, e3, ← map_add, ← map_sub, h, map_zero]

/-- The degree-zero projection of the sum model sequence. -/
def sumP0 : (σ.toModel.sum τ.toModel).P0 →ₗ[R] (m''.sum n'').P0 :=
  LinearMap.codRestrict _ (((σ.S.π1.prodMap τ.S.π1).prodMap SE.cech.π0) ∘ₗ
    (kerM (cech2 E.r0 E.r1) (σ.toModel.sumV τ.toModel)).subtype) fun w => by
    have h := congrArg SE.cech.π1 (LinearMap.mem_ker.mp w.2)
    have e1 := LinearMap.congr_fun σ.cu1' w.1.1.1
    have e2 := LinearMap.congr_fun τ.cu1' w.1.1.2
    have e3 := LinearMap.congr_fun SE.cech.cπ w.1.2
    simp only [LinearMap.comp_apply] at e1 e2 e3
    simp only [coneOut_apply, LinearMap.coprod_apply, map_sub, map_add, map_zero] at h
    show m''.u1 (σ.S.π1 w.1.1.1) + n''.u1 (τ.S.π1 w.1.1.2) -
      cech2 E''.r0 E''.r1 (SE.cech.π0 w.1.2) = 0
    rw [← e1, ← e2, e3]
    exact h

lemma cone_J (t : (m'.P1 × n'.P1) × (E'.E0 × E'.E1)) :
    coneOut (cech2 E.r0 E.r1) (σ.toModel.sumV τ.toModel)
        (((σ.S.i1.prodMap τ.S.i1).prodMap SE.cech.i0) t) =
      SE.cech.i1 (coneOut (cech2 E'.r0 E'.r1) (m'.sumV n') t) := by
  have e1 := LinearMap.congr_fun σ.cu1 t.1.1
  have e2 := LinearMap.congr_fun τ.cu1 t.1.2
  have e3 := LinearMap.congr_fun SE.cech.ci t.2
  simp only [LinearMap.comp_apply] at e1 e2 e3
  show σ.u1 (σ.S.i1 t.1.1) + τ.u1 (τ.S.i1 t.1.2) - cech2 E.r0 E.r1 (SE.cech.i0 t.2) = _
  rw [e1, e2, e3, ← map_add, ← map_sub]
  rfl

lemma cone_P (t : (σ.P1 × τ.P1) × (E.E0 × E.E1)) :
    SE.cech.π1 (coneOut (cech2 E.r0 E.r1) (σ.toModel.sumV τ.toModel) t) =
      coneOut (cech2 E''.r0 E''.r1) (m''.sumV n'') (((σ.S.π1.prodMap τ.S.π1).prodMap SE.cech.π0) t) := by
  have e1 := LinearMap.congr_fun σ.cu1' t.1.1
  have e2 := LinearMap.congr_fun τ.cu1' t.1.2
  have e3 := LinearMap.congr_fun SE.cech.cπ t.2
  simp only [LinearMap.comp_apply] at e1 e2 e3
  show SE.cech.π1 (σ.u1 t.1.1 + τ.u1 t.1.2 - cech2 E.r0 E.r1 t.2) =
    m''.u1 (σ.S.π1 t.1.1) + n''.u1 (τ.S.π1 t.1.2) - cech2 E''.r0 E''.r1 (SE.cech.π0 t.2)
  rw [map_sub, map_add, e1, e2, e3]

/-- **The sum model sequence is short exact in degree zero.** -/
theorem sum_ses : ShortExact (sumI0 σ τ) (sumP0 σ τ) := by
  have hJ := (σ.S.h1.prodMap τ.S.h1).prodMap SE.cech.h0
  refine ⟨fun x y h => Subtype.ext (hJ.inj (congrArg Subtype.val h)), fun w => ⟨fun hw => ?_, ?_⟩,
    fun w'' => ?_⟩
  · obtain ⟨t, ht⟩ := (hJ.exact w.1).mp (congrArg Subtype.val hw)
    have hmem : t ∈ kerM (cech2 E'.r0 E'.r1) (m'.sumV n') := by
      apply SE.cech.h1.inj
      rw [map_zero, ← cone_J, ht]
      exact w.2
    exact ⟨⟨t, hmem⟩, Subtype.ext ht⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (hJ.exact.apply_apply_eq_zero x.1)
  · obtain ⟨t, ht⟩ := hJ.surj w''.1
    have hδ : SE.cech.π1 (coneOut (cech2 E.r0 E.r1) (σ.toModel.sumV τ.toModel) t) = 0 := by
      rw [cone_P, ht]
      exact w''.2
    obtain ⟨δ', hδ'⟩ := (SE.cech.h1.exact _).mp hδ
    obtain ⟨s, hs⟩ := m'.sumV_surj n' δ'
    have hmem : t - ((σ.S.i1.prodMap τ.S.i1).prodMap SE.cech.i0) s ∈
        kerM (cech2 E.r0 E.r1) (σ.toModel.sumV τ.toModel) := by
      rw [LinearMap.mem_ker, map_sub, cone_J, hs, hδ', sub_self]
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show ((σ.S.π1.prodMap τ.S.π1).prodMap SE.cech.π0) (t - _) = w''.1
    rw [map_sub, hJ.exact.apply_apply_eq_zero, sub_zero, ht]

/-- **The sum of two models of a short exact sequence**, over the sum models of the outer
terms. -/
def sum : SE.Model (m'.sum n') (m''.sum n'') where
  P0 := (σ.toModel.sum τ.toModel).P0
  P1 := (σ.toModel.sum τ.toModel).P1
  dP := (σ.toModel.sum τ.toModel).dP
  u0 := (σ.toModel.sum τ.toModel).u0
  u1 := (σ.toModel.sum τ.toModel).u1
  model := (σ.toModel.sum τ.toModel).model
  hP0 := fun p => by
    have := (σ.toModel.sum τ.toModel).hP0 p
    simp only [RRBunModel.Model.sum] at this ⊢
    omega
  hP1 := fun p => by
    have := (σ.toModel.sum τ.toModel).hP1 p
    simp only [RRBunModel.Model.sum] at this ⊢
    omega
  S := { i0 := sumI0 σ τ, π0 := sumP0 σ τ, i1 := σ.S.i1.prodMap τ.S.i1,
         π1 := σ.S.π1.prodMap τ.S.π1, h0 := sum_ses σ τ, h1 := σ.S.h1.prodMap τ.S.h1,
         ci := LinearMap.ext fun _ => rfl, cπ := LinearMap.ext fun _ => rfl }
  cu0 := LinearMap.ext fun _ => rfl
  cu0' := LinearMap.ext fun _ => rfl
  cu1 := LinearMap.ext fun y => by
    have e1 := LinearMap.congr_fun σ.cu1 y.1
    have e2 := LinearMap.congr_fun τ.cu1 y.2
    simp only [LinearMap.comp_apply] at e1 e2
    show σ.u1 (σ.S.i1 y.1) + τ.u1 (τ.S.i1 y.2) = SE.cech.i1 (m'.u1 y.1 + n'.u1 y.2)
    rw [e1, e2, map_add]
  cu1' := LinearMap.ext fun y => by
    have e1 := LinearMap.congr_fun σ.cu1' y.1
    have e2 := LinearMap.congr_fun τ.cu1' y.2
    simp only [LinearMap.comp_apply] at e1 e2
    show SE.cech.π1 (σ.u1 y.1 + τ.u1 y.2) = m''.u1 (σ.S.π1 y.1) + n''.u1 (τ.S.π1 y.2)
    rw [map_add, e1, e2]

/-- The strict map of model sequences `σ → σ.sum τ`. -/
def inlHom : σ.Hom (sum σ τ) where
  g := { g0 := (σ.toModel.inlHom τ.toModel).g0, g1 := (σ.toModel.inlHom τ.toModel).g1,
         comm := (σ.toModel.inlHom τ.toModel).comm, hu0 := (σ.toModel.inlHom τ.toModel).hu0,
         hu1 := (σ.toModel.inlHom τ.toModel).hu1 }
  g' := m'.inlHom n'
  g'' := m''.inlHom n''
  c0 := LinearMap.ext fun x => Subtype.ext (Prod.ext (Prod.ext
    (LinearMap.congr_fun σ.S.ci x) (by show (0 : τ.P1) = τ.S.i1 0; rw [map_zero]))
    (LinearMap.congr_fun σ.cu0 x))
  c1 := LinearMap.ext fun x => by
    show (σ.S.i1 x, (0 : τ.P1)) = (σ.S.i1 x, τ.S.i1 0); rw [map_zero]
  c0' := LinearMap.ext fun x => Subtype.ext (Prod.ext (Prod.ext
    (LinearMap.congr_fun σ.S.cπ x).symm (by show τ.S.π1 0 = (0 : n''.P1); rw [map_zero]))
    (LinearMap.congr_fun σ.cu0' x))
  c1' := LinearMap.ext fun x => by
    show (σ.S.π1 x, τ.S.π1 0) = (σ.S.π1 x, (0 : n''.P1)); rw [map_zero]

/-- The strict map of model sequences `τ → σ.sum τ`. -/
def inrHom : τ.Hom (sum σ τ) where
  g := { g0 := (σ.toModel.inrHom τ.toModel).g0, g1 := (σ.toModel.inrHom τ.toModel).g1,
         comm := (σ.toModel.inrHom τ.toModel).comm, hu0 := (σ.toModel.inrHom τ.toModel).hu0,
         hu1 := (σ.toModel.inrHom τ.toModel).hu1 }
  g' := m'.inrHom n'
  g'' := m''.inrHom n''
  c0 := LinearMap.ext fun x => Subtype.ext (Prod.ext (Prod.ext
    (by show (0 : σ.P1) = σ.S.i1 0; rw [map_zero])
    (LinearMap.congr_fun τ.S.ci x)) (LinearMap.congr_fun τ.cu0 x))
  c1 := LinearMap.ext fun x => by
    show ((0 : σ.P1), τ.S.i1 x) = (σ.S.i1 0, τ.S.i1 x); rw [map_zero]
  c0' := LinearMap.ext fun x => Subtype.ext (Prod.ext (Prod.ext
    (by show σ.S.π1 0 = (0 : m''.P1); rw [map_zero])
    (LinearMap.congr_fun τ.S.cπ x).symm) (LinearMap.congr_fun τ.cu0' x))
  c1' := LinearMap.ext fun x => by
    show (σ.S.π1 0, τ.S.π1 x) = ((0 : m''.P1), τ.S.π1 x); rw [map_zero]

end SES.Model

variable [Nontrivial R]

lemma cmp_comp (F : RRBunModel R) (a b c : F.Model) :
    (F.cmp b c).toLinearMap ∘ₗ (F.cmp a b).toLinearMap = (F.cmp a c).toLinearMap :=
  LinearMap.ext fun φ => F.cmp_trans a b c φ

lemma cmp_self' (F : RRBunModel R) (a : F.Model) : (F.cmp a a).toLinearMap = LinearMap.id :=
  LinearMap.ext fun φ => F.cmp_self a φ

/-- **Additivity is independent of all the models** (Deligne (11.1.3)): for models `σ` (over
`m'`, `m''`) and `τ` (over `n'`, `n''`) of a short exact sequence of bundles, the comparisons
of `λ(E)`, `λ(E')`, `λ(E'')` intertwine `σ.add` and `τ.add`. -/
theorem SES.Model.add_indep (σ : SE.Model m' m'') (τ : SE.Model n' n'') (φ : σ.toModel.lam) :
    TensorProduct.map (E'.cmp m' n').toLinearMap (E''.cmp m'' n'').toLinearMap (σ.add φ) =
      τ.add (E.cmp σ.toModel τ.toModel φ) := by
  have A := SES.Model.add_natural (SES.Model.inlHom σ τ) φ
  have B := SES.Model.add_natural (SES.Model.inrHom σ τ) (E.cmp σ.toModel τ.toModel φ)
  rw [cmp_trans] at B
  rw [← B] at A
  have C := congrArg (TensorProduct.map (E'.cmp (m'.sum n') n').toLinearMap
    (E''.cmp (m''.sum n'') n'').toLinearMap) A
  simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, cmp_comp, cmp_self',
    TensorProduct.map_id, LinearMap.id_apply] at C
  exact C

/-- **`lamAdd` is computed by any model of the sequence** over the given models. -/
theorem SES.lamAdd_eq (SE : SES E' E E'') (σ : SE.Model E'.self E''.self) (φ : E.lam) :
    SE.lamAdd φ = σ.add (E.cmp E.self σ.toModel φ) := by
  have h := SES.Model.add_indep (SE.exists_model E'.self E''.self).some σ
    (E.cmp E.self (SE.exists_model E'.self E''.self).some.toModel φ)
  rw [cmp_self', cmp_self', TensorProduct.map_id, LinearMap.id_apply, cmp_trans] at h
  exact h

end RR.RRBunModel

end ArithCoh.Deligne
