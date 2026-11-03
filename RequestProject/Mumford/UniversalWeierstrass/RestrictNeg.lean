import RequestProject.Mumford.UniversalWeierstrass.LambdaNeg
import RequestProject.Mumford.UniversalWeierstrass.LambdaVar
import RequestProject.Infrastructure.DetSES

/-!
# Restriction sequences in negative degree and their determinant isomorphisms

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §33 and the committed receipt.

**Graded pieces.** `FQ w = Fil w / Fil (w − 1)` is `𝒪(w·O)|_O` (near `O`, `𝒪(w·O)` is the span of
the monomials of weight `≤ w`). `fqEquiv : FQ w ≃ k` is the leading coefficient, and the generator
`fqGen w` is the class of the monomial of weight `w`.

**The sequences** `0 → 𝒪(−(m+1)·O) → 𝒪(−m·O) → 𝒪(−m·O)|_O → 0`, `m ≥ 1`. Both `H⁰` vanish, so
the long exact sequence is `0 → FQ(−m) --δ--> H¹(−(m+1)) --π--> H¹(−m) → 0`:
* `deltaNeg`: lift `[h]` to the cochain `(0, h)` and take the class of `d(0, h) = −h`;
* `piNeg`: induced by `Fil(−(m+1)) ⊂ Fil(−m)`;
* `splitNeg`: the coordinate splitting, which proves exactness.

**The determinant isomorphism** `restrictNeg m : λ(𝒪(−m·O)) ≃ λ(𝒪(−(m+1)·O)) ⊗ 𝒪(−m·O)|_O`.
`restrictNeg_gen`: for **every** splitting `s` of `δ`, every basis `bF` of the fibre, and the basis
`b = π ∘ s.ℓ` of `H¹(−m)`, it sends `det(b)^∨ ↦ det(δ bF, s.ℓ)^∨ ⊗ bF`. So it is the determinant
of the exact sequence and involves no choice.

**`m = 0`.** `0 → 𝒪(−O) → 𝒪 → 𝒪|_O → 0`. Here `H⁰(𝒪) ≅ 𝒪|_O` (evaluation, `evO`), and
`H¹(𝒪(−O)) ≅ H¹(𝒪)` (`piNegZero`). `restrictNegZero : λ(𝒪) ≃ λ(𝒪(−O)) ⊗ 𝒪|_O`, and
`restrictNegZero_gen`: `det(t) ⊗ det(π e)^∨ ↦ det(e)^∨ ⊗ ev(t)` for every pair of bases.
-/

open Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split Basis_det_mul_det)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### Graded pieces `FQ w = 𝒪(w·O)|_O` -/

/-- `𝒪(w·O)|_O = Fil w / Fil (w − 1)`. -/
abbrev FQ (w : ℤ) := ↥(Fil W w) ⧸ (Fil W (w - 1)).comap (Fil W w).subtype

lemma wtIdx_mem_Fil (w : ℤ) : ovBasis W (wtIdx w) ∈ Fil W w :=
  basis_mem_Fil _ (by rw [wt_wtIdx])

/-- The generator: the class of the monomial of weight `w`. -/
def fqGen (w : ℤ) : FQ W w := Submodule.Quotient.mk ⟨_, wtIdx_mem_Fil W w⟩

/-- The leading coefficient `FQ w → k`. -/
def fqCoeff (w : ℤ) : FQ W w →ₗ[k] k :=
  Submodule.liftQ _ (lc W w ∘ₗ (Fil W w).subtype) (by
    intro h hh
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hh
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    exact lc_eq_zero_of_mem hh)

lemma fqCoeff_mk (w : ℤ) (h : Fil W w) : fqCoeff W w (Submodule.Quotient.mk h) = lc W w h := rfl

lemma fqCoeff_gen (w : ℤ) : fqCoeff W w (fqGen W w) = 1 := by
  rw [fqGen, fqCoeff_mk]
  have := lc_basis (W := W) (wtIdx w)
  rwa [wt_wtIdx] at this

lemma mk_eq_smul_fqGen (w : ℤ) (h : Fil W w) :
    (Submodule.Quotient.mk h : FQ W w) = lc W w h • fqGen W w := by
  rw [fqGen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul]
  refine mem_Fil_pred (sub_mem h.2 (Submodule.smul_mem _ _ (wtIdx_mem_Fil W w))) ?_
  rw [map_sub, map_smul]
  have := lc_basis (W := W) (wtIdx w)
  rw [wt_wtIdx] at this
  rw [this, smul_eq_mul, mul_one, sub_self]

/-- **`𝒪(w·O)|_O` is free of rank one** on `fqGen w`. -/
def fqEquiv (w : ℤ) : FQ W w ≃ₗ[k] k :=
  LinearEquiv.ofLinear (fqCoeff W w) (LinearMap.toSpanSingleton k _ (fqGen W w))
    (LinearMap.ext_ring (by simp [fqCoeff_gen]))
    (by
      ext h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.id_coe, id_eq, Submodule.mkQ_apply]
      rw [fqCoeff_mk, ← mk_eq_smul_fqGen])

/-- The basis `fqGen w`. -/
def fqBasis (w : ℤ) : Basis Unit k (FQ W w) :=
  (Basis.singleton Unit k).map (fqEquiv W w).symm

lemma fqBasis_apply (w : ℤ) (u : Unit) : fqBasis W w u = fqGen W w := by
  rw [fqBasis, Basis.map_apply, Basis.singleton_apply, LinearEquiv.symm_apply_eq]
  exact (fqCoeff_gen W w).symm

lemma finrank_FQw (w : ℤ) : finrank k (FQ W w) = 1 := by
  rw [LinearEquiv.finrank_eq (fqEquiv W w), finrank_self]

/-- The basis `fqGen w`, indexed by `Fin (finrank)`. -/
def fqTop (w : ℤ) : Basis (Fin (finrank k (FQ W w))) k (FQ W w) :=
  (fqBasis W w).reindex ((Equiv.ofUnique Unit (Fin 1)).trans (finCongr (finrank_FQw W w).symm))

lemma fqTop_apply (w : ℤ) (i) : fqTop W w i = fqGen W w := by
  rw [fqTop, Basis.reindex_apply, fqBasis_apply]

/-! ### The maps of the long exact sequence -/

lemma neg_succ (m : ℕ) : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by push_cast; ring

lemma Fil_succ_le (m : ℕ) : Fil W (-((m + 1 : ℕ) : ℤ)) ≤ Fil W (-(m : ℤ)) :=
  Fil_mono W (by push_cast; omega)

/-- **The connecting map** `δ : 𝒪(−m·O)|_O → H¹(𝒪(−(m+1)·O))`, `[h] ↦ [−h]`. -/
def deltaNeg (m : ℕ) : FQ W (-(m : ℤ)) →ₗ[k] H1Neg W (m + 1) :=
  Submodule.liftQ _ (-((LinearMap.range (dNeg W (m + 1))).mkQ ∘ₗ (Fil W (-(m : ℤ))).subtype)) (by
    intro h hh
    rw [Submodule.mem_comap, Submodule.subtype_apply, ← neg_succ] at hh
    rw [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply]
    exact ⟨(0, -⟨_, hh⟩), by rw [dNeg_apply]; simp⟩)

lemma deltaNeg_mk (m : ℕ) (h : Fil W (-(m : ℤ))) :
    deltaNeg W m (Submodule.Quotient.mk h) = -(Submodule.Quotient.mk (h : OvRing W)) := rfl

lemma range_dNeg_le (m : ℕ) : LinearMap.range (dNeg W (m + 1)) ≤ LinearMap.range (dNeg W m) := by
  rintro _ ⟨⟨f, h⟩, rfl⟩
  exact ⟨(f, ⟨h, Fil_succ_le W m h.2⟩), rfl⟩

/-- `π : H¹(𝒪(−(m+1)·O)) → H¹(𝒪(−m·O))`. -/
def piNeg (m : ℕ) : H1Neg W (m + 1) →ₗ[k] H1Neg W m :=
  Submodule.mapQ _ _ LinearMap.id (range_dNeg_le W m)

lemma piNeg_mk (m : ℕ) (v : OvRing W) :
    piNeg W m (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := rfl

/-- The coordinates of `H¹(𝒪(−n·O))` on classes. -/
def h1CoordQ (n : ℕ) (hn : 1 ≤ n) : H1Neg W n →ₗ[k] (Fin n → k) :=
  (h1NegEquiv W hn).toLinearMap

lemma h1CoordQ_mk (n : ℕ) (hn : 1 ≤ n) (v : OvRing W) :
    h1CoordQ W n hn (Submodule.Quotient.mk v) = h1Coord W n v := rfl

lemma h1Neg_ext {n : ℕ} (hn : 1 ≤ n) {x y : H1Neg W n} (h : h1CoordQ W n hn x = h1CoordQ W n hn y) :
    x = y := (h1NegEquiv W hn).injective h

lemma h1Coord_basis (n : ℕ) (q : ℤ × Fin 3) (j : Fin n) :
    h1Coord W n (ovBasis W q) j = if q = wtIdx (negWt j) then 1 else 0 := by
  rw [h1Coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma negWt_last (m : ℕ) (_hm : 1 ≤ m) : negWt m = -(m : ℤ) := by
  simp only [negWt]; rw [if_neg (by omega)]

lemma negIdx_ne (m : ℕ) (hm : 1 ≤ m) (j : Fin m) : wtIdx (-(m : ℤ)) ≠ wtIdx (negWt j) := by
  intro h
  have := congrArg wt h
  rw [wt_wtIdx, wt_wtIdx] at this
  have := negWt_gt j.isLt
  omega

lemma negIdx_inj {n : ℕ} {i j : Fin n} (h : wtIdx (negWt i) = wtIdx (negWt j)) : i = j := by
  have := congrArg wt h
  rw [wt_wtIdx, wt_wtIdx] at this
  exact Fin.ext (negWt_injective this)

/-- **The coordinate splitting of `δ`** (`m ≥ 1`): the complement is spanned by the classes of
weights `1, −1, …, −(m−1)`. -/
def splitNeg (m : ℕ) (hm : 1 ≤ m) : Split (deltaNeg W m) m where
  ℓ j := Submodule.Quotient.mk (ovBasis W (wtIdx (negWt j)))
  π := LinearMap.pi fun j => (LinearMap.proj (Fin.castSucc j)) ∘ₗ h1CoordQ W (m + 1) (by omega)
  π_u x := by
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    funext j
    simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, Pi.zero_apply]
    rw [deltaNeg_mk, map_neg, h1CoordQ_mk, Pi.neg_apply, h1Coord_apply,
      mem_Fil.mp h.2 _ (by rw [wt_wtIdx, Fin.val_castSucc]; exact negWt_gt j.isLt),
      neg_zero]
  π_ℓ j := by
    funext j'
    simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval]
    rw [h1CoordQ_mk, h1Coord_basis, Pi.single_apply]
    by_cases hjj : j' = j
    · subst hjj; simp
    · rw [if_neg (fun e => hjj (by
        have := negIdx_inj (n := m + 1) (i := Fin.castSucc j) (j := Fin.castSucc j') e
        exact (Fin.castSucc_injective _ this).symm)), if_neg hjj]
  ker x hx := by
    refine ⟨-(h1CoordQ W (m + 1) (by omega) x (Fin.last m)) • fqGen W (-(m : ℤ)), ?_⟩
    apply h1Neg_ext W (n := m + 1) (by omega)
    funext j
    rw [map_smul, map_smul, fqGen, deltaNeg_mk, map_neg, h1CoordQ_mk, Pi.smul_apply, Pi.neg_apply,
      h1Coord_basis]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [if_pos (by rw [Fin.val_last, negWt_last m hm])]; simp
    · rw [Fin.val_castSucc, if_neg (negIdx_ne m hm j)]
      have := congrFun hx j
      simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
        Function.eval, Pi.zero_apply] at this
      rw [this]; simp
  inj := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    rw [← sub_eq_zero]
    obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (a - b)
    rw [← hh] at hab ⊢
    have := congrFun (congrArg (h1CoordQ W (m + 1) (by omega)) hab) (Fin.last m)
    rw [deltaNeg_mk, map_neg, h1CoordQ_mk, map_zero, Pi.neg_apply, h1Coord_apply,
      show negWt (Fin.last m) = -(m : ℤ) from negWt_last m hm, Pi.zero_apply, neg_eq_zero] at this
    rw [mk_eq_smul_fqGen, show lc W (-(m : ℤ)) h = 0 from this, zero_smul]

lemma h1CoordQ_piNeg (m : ℕ) (hm : 1 ≤ m) (y : H1Neg W (m + 1)) (i : Fin m) :
    h1CoordQ W m hm (piNeg W m y) i = h1CoordQ W (m + 1) (by omega) y (Fin.castSucc i) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [piNeg_mk, h1CoordQ_mk, h1CoordQ_mk, h1Coord_apply, h1Coord_apply, Fin.val_castSucc]

lemma h1NegBasis_repr (m : ℕ) (hm : 1 ≤ m) (x : H1Neg W m) (i) :
    (h1NegBasis W hm).repr x i = h1CoordQ W m hm x ((finCongr (finrank_H1Neg W hm)) i) := by
  rw [h1NegBasis, Basis.repr_reindex_apply, Basis.ofEquivFun_repr_apply]; rfl

/-- The reference basis of `H¹(𝒪(−(m+1)·O))`, adapted to `δ`. -/
def h1AdBasis (m : ℕ) (hm : 1 ≤ m) : Basis (Fin (finrank k (H1Neg W (m + 1)))) k (H1Neg W (m + 1)) :=
  (splitNeg W m hm).top (fqTop W (-(m : ℤ)))

/-- **The determinant isomorphism of `0 → 𝒪(−(m+1)·O) → 𝒪(−m·O) → 𝒪(−m·O)|_O → 0`**:
`λ(𝒪(−m·O)) ≃ λ(𝒪(−(m+1)·O)) ⊗ 𝒪(−m·O)|_O`. -/
def restrictNeg (m : ℕ) (hm : 1 ≤ m) : lamNeg W m ≃ₗ[k] lamNeg W (m + 1) ⊗[k] FQ W (-(m : ℤ)) :=
  (genBasis (h1NegBasis W hm) (h0NegBasis W hm)).equiv
    ((genBasis (h1AdBasis W m hm) (h0NegBasis W (by omega : 1 ≤ m + 1))).tensorProduct
      (fqBasis W (-(m : ℤ)))) (Equiv.prodPUnit (Fin 1)).symm

lemma restrictNeg_ref (m : ℕ) (hm : 1 ≤ m) :
    restrictNeg W m hm (gen (h1NegBasis W hm) (h0NegBasis W hm)) =
      gen (h1AdBasis W m hm) (h0NegBasis W (by omega : 1 ≤ m + 1)) ⊗ₜ fqGen W (-(m : ℤ)) := by
  have := (genBasis (h1NegBasis W hm) (h0NegBasis W hm)).equiv_apply 0
    ((genBasis (h1AdBasis W m hm) (h0NegBasis W (by omega : 1 ≤ m + 1))).tensorProduct
      (fqBasis W (-(m : ℤ)))) (Equiv.prodPUnit (Fin 1)).symm
  simp only [ArithCoh.Infrastructure.genBasis_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, fqBasis_apply] at this
  exact this

/-- **`restrictNeg` is the determinant of the exact sequence, with no choice**: for every splitting
`s` of `δ`, every basis `bF` of `𝒪(−m·O)|_O`, and the basis `b = π ∘ s.ℓ` of `H¹(𝒪(−m·O))`,
`det(b)^∨ ↦ det(δ bF, s.ℓ)^∨ ⊗ bF`. -/
theorem restrictNeg_gen (m : ℕ) (hm : 1 ≤ m) (s : Split (deltaNeg W m) m)
    (bF : Basis (Fin (finrank k (FQ W (-(m : ℤ))))) k (FQ W (-(m : ℤ))))
    (b : Basis (Fin (finrank k (H1Neg W m))) k (H1Neg W m))
    (hb : ∀ j : Fin m, b ((finCongr (finrank_H1Neg W hm)).symm j) = piNeg W m (s.ℓ j)) :
    restrictNeg W m hm (gen b (h0NegBasis W hm)) =
      gen (s.top bF) (h0NegBasis W (by omega : 1 ≤ m + 1)) ⊗ₜ
        bF (Fin.cast (finrank_FQw W _).symm 0) := by
  set B0 := h1NegBasis W hm
  set T0 := h1AdBasis W m hm
  set e0 := h0NegBasis W hm
  set e1 := h0NegBasis W (by omega : 1 ≤ m + 1)
  set c := finCongr (finrank_H1Neg W hm)
  -- the coordinate determinant
  set D := (Matrix.of fun i j => (splitNeg W m hm).π (s.ℓ j) i).det
  have hBD : B0.det b = D := by
    rw [Basis.det_apply, ← Matrix.det_reindex_self c]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, Matrix.of_apply]
    rw [hb, h1NegBasis_repr, Equiv.apply_symm_apply, h1CoordQ_piNeg]
    rfl
  have hT := Split.top_det (splitNeg W m hm) s (fqTop W (-(m : ℤ))) bF
  set c3 := (fqTop W (-(m : ℤ))).det bF
  have hc3 : bF (Fin.cast (finrank_FQw W _).symm 0) = c3 • fqGen W (-(m : ℤ)) := by
    rw [show c3 = _ from ArithCoh.Infrastructure.det_rank_one (finrank_FQw W _) (fqTop W _) bF]
    haveI : Subsingleton (Fin (finrank k (FQ W (-(m : ℤ))))) := by
      rw [finrank_FQw]; infer_instance
    conv_lhs => rw [← (fqTop W (-(m : ℤ))).sum_repr (bF _)]
    rw [Finset.sum_eq_single (Fin.cast (finrank_FQw W _).symm 0)
      (fun i _ hi => absurd (Subsingleton.elim i _) hi) (fun h => absurd (Finset.mem_univ _) h),
      fqTop_apply]
  have h1 := Basis_det_mul_det b B0
  have h2 := Basis_det_mul_det (s.top bF) T0
  rw [gen_change B0 b e0 e0, Basis.det_self, one_mul, map_smul, restrictNeg_ref,
    gen_change T0 (s.top bF) e1 e1, Basis.det_self, one_mul, hc3, TensorProduct.smul_tmul_smul]
  congr 1
  rw [show T0.det (s.top bF) = c3 * D from hT] at h2
  rw [hBD] at h1
  linear_combination (s.top bF).det T0 * c3 * h1 - b.det B0 * h2

/-! ### `m = 0`: `0 → 𝒪(−O) → 𝒪 → 𝒪|_O → 0` -/

lemma mem_Fil_zero_of_Mtw {h : OvRing W} (hh : h ∈ Mtw W 0) : h ∈ Fil W 0 := by
  have := (SetLike.ext_iff.mp (Mtw_eq_Fil (W := W) 0) h).mp hh
  simpa using this

/-- **Evaluation at `O`**, `H⁰(𝒪) → 𝒪|_O`. -/
def evO : H0N W 0 →ₗ[k] FQ W 0 where
  toFun a := Submodule.Quotient.mk ⟨((a : ZRing W × Mtw W 0).2 : OvRing W),
    mem_Fil_zero_of_Mtw W (a : ZRing W × Mtw W 0).2.2⟩
  map_add' a b := rfl
  map_smul' c a := rfl

lemma range_dNeg_one_le : LinearMap.range (dNeg W 1) ≤ LinearMap.range (dN W 0) := by
  rintro _ ⟨⟨f, h⟩, rfl⟩
  refine ⟨(f, ⟨h, ?_⟩), rfl⟩
  rw [Mtw_eq_Fil]; exact Fil_mono W (by norm_num) h.2

/-- `π : H¹(𝒪(−O)) → H¹(𝒪)`. -/
def piNegZero : H1Neg W 1 →ₗ[k] H1N W 0 :=
  Submodule.mapQ _ _ LinearMap.id (range_dNeg_one_le W)

lemma wtIdx_one : wtIdx 1 = i₀ := by
  rw [show (1 : ℤ) = wt i₀ by simp [wt, i₀], wtIdx_wt]

lemma evO_h0bZero (i) : evO W (h0bZero W i) = fqGen W 0 := by
  rw [h0bZero, Basis.reindex_apply, h0Basis_apply]
  generalize (finCongr (finrank_H0N W 0).symm).symm i = j
  have hj : (j : ℕ) = 0 := by have := j.isLt; have h1 : rk 0 = 1 := rfl; omega
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  show ovBasis W (secIdx j) = ovBasis W (wtIdx 0)
  rw [hj, secIdx, secWt, if_pos rfl]

lemma piNegZero_h1NegBasis (i) : piNegZero W (h1NegBasis W (le_refl 1) i) = h1bZero W
    ((finCongr (finrank_H1N_zero W).symm) ((finCongr (finrank_H1Neg W (le_refl 1))) i)) := by
  have hb : h1NegBasis W (le_refl 1) i = Submodule.Quotient.mk (ovBasis W (wtIdx 1)) := by
    apply h1Neg_ext W (le_refl 1)
    funext j
    rw [show h1CoordQ W 1 (le_refl 1) (h1NegBasis W (le_refl 1) i) j =
      (h1NegBasis W (le_refl 1)).repr (h1NegBasis W (le_refl 1) i) ((finCongr _).symm j) by
        rw [h1NegBasis_repr, Equiv.apply_symm_apply], Basis.repr_self, h1CoordQ_mk, h1Coord_basis]
    have hj : j = 0 := Subsingleton.elim _ _
    haveI : Subsingleton (Fin (finrank k (H1Neg W 1))) := by
      rw [finrank_H1Neg W (le_refl 1)]; infer_instance
    have hi : (finCongr (finrank_H1Neg W (le_refl 1))).symm j = i := Subsingleton.elim _ _
    subst hj
    rw [hi, Finsupp.single_eq_same]
    simp [negWt]
  rw [hb, h1bZero, Basis.reindex_apply, h1NBasis_apply, wtIdx_one]
  rfl

/-- **The determinant isomorphism of `0 → 𝒪(−O) → 𝒪 → 𝒪|_O → 0`**:
`λ(𝒪) ≃ λ(𝒪(−O)) ⊗ 𝒪|_O`. -/
def restrictNegZero : lam W 0 ≃ₗ[k] lamNeg W 1 ⊗[k] FQ W 0 :=
  (genBasis (h1bZero W) (h0bZero W)).equiv
    ((genBasis (h1NegBasis W (le_refl 1)) (h0NegBasis W (le_refl 1))).tensorProduct (fqBasis W 0))
    (Equiv.prodPUnit (Fin 1)).symm

lemma restrictNegZero_ref :
    restrictNegZero W (lamGen0 W) =
      lamNegGen W (le_refl 1) ⊗ₜ fqGen W 0 := by
  have := (genBasis (h1bZero W) (h0bZero W)).equiv_apply 0
    ((genBasis (h1NegBasis W (le_refl 1)) (h0NegBasis W (le_refl 1))).tensorProduct (fqBasis W 0))
    (Equiv.prodPUnit (Fin 1)).symm
  simp only [ArithCoh.Infrastructure.genBasis_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, fqBasis_apply] at this
  exact this

lemma finrank_H0N_zero : finrank k (H0N W 0) = 1 := by rw [finrank_H0N]; rfl

/-- A vector of a rank-one free module in terms of a basis. -/
lemma rank_one_expand {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} (hn : n = 1)
    (b : Basis (Fin n) k M) (x : M) : x = b.repr x (Fin.cast hn.symm 0) • b (Fin.cast hn.symm 0) := by
  subst hn
  conv_lhs => rw [← b.sum_repr x]
  rw [Fin.sum_univ_one]; rfl

/-- **`restrictNegZero` is the determinant of the exact sequence, with no choice**: for every basis
`t` of `H⁰(𝒪)`, every basis `e` of `H¹(𝒪(−O))` and `b = π e` of `H¹(𝒪)`,
`det(t) ⊗ det(b)^∨ ↦ det(e)^∨ ⊗ t|_O`. -/
theorem restrictNegZero_gen (t : Basis (Fin (finrank k (H0N W 0))) k (H0N W 0))
    (e : Basis (Fin (finrank k (H1Neg W 1))) k (H1Neg W 1))
    (b : Basis (Fin (finrank k (H1N W 0))) k (H1N W 0))
    (hb : b (Fin.cast (finrank_H1N_zero W).symm 0) =
      piNegZero W (e (Fin.cast (finrank_H1Neg W (le_refl 1)).symm 0))) :
    restrictNegZero W (gen b t) =
      gen e (h0NegBasis W (le_refl 1)) ⊗ₜ evO W (t (Fin.cast (finrank_H0N_zero W).symm 0)) := by
  set B1 := h1NegBasis W (le_refl 1)
  set e0 := h0NegBasis W (le_refl 1)
  have h0 : finrank k (H0N W 0) = 1 := finrank_H0N_zero W
  have hH1 := finrank_H1N_zero W
  have hN1 := finrank_H1Neg W (le_refl 1)
  -- evaluation of `t`
  set a := (h0bZero W).repr (t (Fin.cast h0.symm 0)) (Fin.cast h0.symm 0)
  have ha : (h0bZero W).det t = a := ArithCoh.Infrastructure.det_rank_one h0 _ _
  have hev : evO W (t (Fin.cast h0.symm 0)) = a • fqGen W 0 := by
    conv_lhs => rw [rank_one_expand h0 (h0bZero W) (t _)]
    rw [map_smul, evO_h0bZero]
  -- the `H¹` coefficients
  set β := B1.repr (e (Fin.cast hN1.symm 0)) (Fin.cast hN1.symm 0)
  have hβ : B1.det e = β := ArithCoh.Infrastructure.det_rank_one hN1 _ _
  have hb' : (h1bZero W).det b = β := by
    rw [ArithCoh.Infrastructure.det_rank_one hH1, hb]
    conv_lhs => rw [rank_one_expand hN1 B1 (e _)]
    rw [map_smul, piNegZero_h1NegBasis, map_smul, Basis.repr_self]
    have : (finCongr (finrank_H1N_zero W).symm) ((finCongr hN1) (Fin.cast hN1.symm 0)) =
        Fin.cast hH1.symm 0 := Fin.ext (by simp)
    rw [this, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have h1 := Basis_det_mul_det b (h1bZero W)
  have h2 := Basis_det_mul_det e B1
  rw [hb'] at h1
  rw [hβ] at h2
  rw [gen_change (h1bZero W) b (h0bZero W) t, map_smul, show gen (h1bZero W) (h0bZero W) = lamGen0 W
    from rfl, restrictNegZero_ref, gen_change B1 e e0 e0, Basis.det_self, one_mul, hev,
    show gen B1 e0 = lamNegGen W (le_refl 1) from rfl, TensorProduct.smul_tmul_smul, ha]
  congr 1
  linear_combination a * e.det B1 * h1 - a * b.det (h1bZero W) * h2

end ArithCoh.UniversalWeierstrass
