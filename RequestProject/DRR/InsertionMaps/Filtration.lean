module

public import RequestProject.DRR.InsertionMaps.TwoTerm
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-!
# Actual integral determinant coherence for a three-step filtration

Four actual exact rows form the two paths through a filtration. Only their
module-map squares are inputs. Compatible integral sections are constructed
and their splitting square is proved. Its coordinate determinant gives the
filtration identity in arbitrary supplied generic frames. Thus determinant
coherence is a conclusion, rather than an assumed equality of line maps.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

section Integral
variable {R : Type*} [CommRing R]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Compatibility of four actual exact rows of a filtration. No determinant
or splitting identity is assumed. -/
structure FiltrationSquare (P : ExactRow R A B C) (Q : ExactRow R B D E)
    (U : ExactRow R C F E) (V : ExactRow R A D F) : Prop where
  injection : V.i = Q.i ∘ₗ P.i
  middle : V.q ∘ₗ Q.i = U.i ∘ₗ P.q
  quotient : U.q ∘ₗ V.q = Q.q

namespace FiltrationSquare
variable {P : ExactRow R A B C} {Q : ExactRow R B D E}
  {U : ExactRow R C F E} {V : ExactRow R A D F}
  (H : FiltrationSquare P Q U V)

/-- Push the outer integral section to the quotient of the filtration. -/
def quotientSection (t : Q.Section) : U.Section :=
  ⟨V.q ∘ₗ t.1, by
    ext e
    change U.q (V.q (t.1 e)) = e
    rw [show U.q (V.q (t.1 e)) = Q.q (t.1 e) from
      LinearMap.congr_fun H.quotient (t.1 e)]
    exact LinearMap.congr_fun t.2 e⟩

/-- Lift both quotient pieces through the actual intermediate module. -/
def totalSection (s : P.Section) (t : Q.Section) : V.Section :=
  ⟨((Q.i ∘ₗ s.1).coprod t.1) ∘ₗ (U.split (H.quotientSection t)).symm.toLinearMap, by
    ext f
    let z := (U.split (H.quotientSection t)).symm f
    change V.q (Q.i (s.1 z.1) + t.1 z.2) = f
    have hs : P.q (s.1 z.1) = z.1 := LinearMap.congr_fun s.2 z.1
    rw [map_add, show V.q (Q.i (s.1 z.1)) = U.i (P.q (s.1 z.1)) from
      LinearMap.congr_fun H.middle (s.1 z.1), hs]
    exact (U.split (H.quotientSection t)).apply_symm_apply f⟩

/-- The two independently formed integral splittings agree after the
canonical product reassociation. -/
theorem split_square (s : P.Section) (t : Q.Section) :
    ((P.split s).prodCongr (LinearEquiv.refl R E)).trans (Q.split t) =
      (LinearEquiv.prodAssoc R A C E).trans
        (((LinearEquiv.refl R A).prodCongr (U.split (H.quotientSection t))).trans
          (V.split (H.totalSection s t))) := by
  apply LinearEquiv.ext
  rintro ⟨⟨a,c⟩,e⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  change Q.i (P.i a + s.1 c) + t.1 e =
    V.i a + (H.totalSection s t).1 (U.split (H.quotientSection t) (c,e))
  have hs : (H.totalSection s t).1 (U.split (H.quotientSection t) (c,e)) =
      Q.i (s.1 c) + t.1 e := by
    change ((Q.i ∘ₗ s.1).coprod t.1)
      ((U.split (H.quotientSection t)).symm (U.split (H.quotientSection t) (c,e))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [hs, H.injection, LinearMap.comp_apply, map_add, add_assoc]

end FiltrationSquare
end Integral

section Generic
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Scalar extension preserves an actual splitting square, with all
tensor/product identifications displayed. -/
theorem genericRowSplit_square
    (p : (A × C) ≃ₗ[R] B) (q : (B × E) ≃ₗ[R] D)
    (u : (C × E) ≃ₗ[R] F) (v : (A × F) ≃ₗ[R] D)
    (h : (p.prodCongr (LinearEquiv.refl R E)).trans q =
      (LinearEquiv.prodAssoc R A C E).trans
        (((LinearEquiv.refl R A).prodCongr u).trans v)) :
    ((genericRowSplit (K := K) p).prodCongr (LinearEquiv.refl K (K ⊗[R] E))).trans
        (genericRowSplit (K := K) q) =
      (LinearEquiv.prodAssoc K (K ⊗[R] A) (K ⊗[R] C) (K ⊗[R] E)).trans
        (((LinearEquiv.refl K (K ⊗[R] A)).prodCongr (genericRowSplit (K := K) u)).trans
          (genericRowSplit (K := K) v)) := by
  have hpure (k : K) (a : A) (c : C) (e : E) :
      genericRowSplit (K := K) q
        (genericRowSplit (K := K) p (k ⊗ₜ[R] a, k ⊗ₜ[R] c), k ⊗ₜ[R] e) =
      genericRowSplit (K := K) v
        (k ⊗ₜ[R] a, genericRowSplit (K := K) u (k ⊗ₜ[R] c, k ⊗ₜ[R] e)) := by
    rw [genericRowSplit_tmul, genericRowSplit_tmul,
      genericRowSplit_tmul, genericRowSplit_tmul]
    exact congrArg (fun z : D => k ⊗ₜ[R] z) (LinearEquiv.congr_fun h ((a,c),e))
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, TensorProduct.tmul_zero] using hpure k a 0 0
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k c
      simpa only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
        TensorProduct.tmul_zero] using hpure k 0 c 0
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k e
    simpa only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
      LinearMap.inr_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, TensorProduct.tmul_zero, Prod.zero_eq_mk] using hpure k 0 0 e

variable (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
  (c : IntegralDeterminantData R K C) (d : IntegralDeterminantData R K D)
  (e : IntegralDeterminantData R K E) (f : IntegralDeterminantData R K F)
  {P : ExactRow R A B C} {Q : ExactRow R B D E}
  {U : ExactRow R C F E} {V : ExactRow R A D F}

/-- Filtration multiplicativity of actual row determinants in arbitrary
supplied generic bases. All four integral section choices disappear. -/
theorem rowScalar_filtration (H : FiltrationSquare P Q U V)
    (s : P.Section) (t : Q.Section) (r : U.Section) (w : V.Section) :
    rowScalar b d e Q t * rowScalar a b c P s =
      rowScalar a d f V w * rowScalar c f e U r := by
  rw [rowScalar_section_independent a d f V (H.totalSection s t) w,
    rowScalar_section_independent c f e U (H.quotientSection t) r]
  let gp := genericRowSplit (K := K) (P.split s)
  let gq := genericRowSplit (K := K) (Q.split t)
  let gu := genericRowSplit (K := K) (U.split (H.quotientSection t))
  let gv := genericRowSplit (K := K) (V.split (H.totalSection s t))
  have hp := rowRankEquality a b c P s
  have hq := rowRankEquality b d e Q t
  have hu := rowRankEquality c f e U (H.quotientSection t)
  have hv := rowRankEquality a d f V (H.totalSection s t)
  have hleft : (a.rank + c.rank) + e.rank = d.rank := by omega
  have hright : a.rank + (c.rank + e.rank) = d.rank := by omega
  have hl := determinantScalar_fin_trans
    (finProdBasis (finProdBasis a.basis c.basis) e.basis)
    (finProdBasis b.basis e.basis) d.basis (congrArg (· + e.rank) hp) hq
    (gp.prodCongr (LinearEquiv.refl K (K ⊗[R] E))) gq
  rw [determinantScalar_fin_prod (finProdBasis a.basis c.basis) e.basis
    b.basis e.basis hp rfl, finCongr_refl, Module.Basis.reindex_refl,
    determinantScalar_refl, mul_one] at hl
  have hr := determinantScalar_fin_trans
    (finProdBasis a.basis (finProdBasis c.basis e.basis))
    (finProdBasis a.basis f.basis) d.basis (congrArg (a.rank + ·) hu) hv
    ((LinearEquiv.refl K (K ⊗[R] A)).prodCongr gu) gv
  rw [determinantScalar_fin_prod a.basis (finProdBasis c.basis e.basis)
    a.basis f.basis rfl hu, finCongr_refl, Module.Basis.reindex_refl,
    determinantScalar_refl, one_mul] at hr
  have ha := determinantScalar_fin_trans
    (finProdBasis (finProdBasis a.basis c.basis) e.basis)
    (finProdBasis a.basis (finProdBasis c.basis e.basis)) d.basis
    (Nat.add_assoc a.rank c.rank e.rank) hright
    (LinearEquiv.prodAssoc K (K ⊗[R] A) (K ⊗[R] C) (K ⊗[R] E))
    (((LinearEquiv.refl K (K ⊗[R] A)).prodCongr gu).trans gv)
  rw [determinantScalar_fin_assoc, mul_one, hr] at ha
  have hs := genericRowSplit_square (K := K) (P.split s) (Q.split t)
    (U.split (H.quotientSection t)) (V.split (H.totalSection s t)) (H.split_square s t)
  change (gp.prodCongr (LinearEquiv.refl K (K ⊗[R] E))).trans gq =
    (LinearEquiv.prodAssoc K (K ⊗[R] A) (K ⊗[R] C) (K ⊗[R] E)).trans
      (((LinearEquiv.refl K (K ⊗[R] A)).prodCongr gu).trans gv) at hs
  rw [hs] at hl
  exact hl.symm.trans ha

end Generic
end ArithCoh.DRR.InsertionMaps
