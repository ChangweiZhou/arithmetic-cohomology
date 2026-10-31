import RequestProject.Deligne.RelDivisor
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Norms on `𝔸¹_S ⊂ ℙ¹_S`, Weil reciprocity and the symbol relations over any base (D3c)

This works over an arbitrary commutative ring `R`, with `S = Spec R`. A monic `f ∈ R[X]` of
degree `d` cuts out a relative effective divisor `V(f) ⊂ 𝔸¹_S`, finite free of degree `d`
(`EffDiv.ofMonic`). It does not meet the point `∞` of `ℙ¹_S`.

* **`nm_ofMonic_eq_resultant`**: `N_{V(f)/S}(g) = Res(f, g)` for `g` of degree `≤ n`.
  - The proof uses Mathlib's induction principle for resultants
    (`induction_of_Splits_of_injective_of_surjective`). This reduces the statement to a split
    `f` over a field.
  - There, `nm_prod_X_sub_C` computes `N_{V(∏(X − aᵢ))}(g) = ∏ g(aᵢ)`, using D3b's additivity
    `nm_add` and the linear case `N_{V(X−a)}(g) = g(a)`.
  - `normMatrix_map` transports the statement along ring maps.
* **`weil_reciprocity`** (Weil reciprocity on `ℙ¹_S`, norm convention, no disjointness needed):
  `N_{V(f)/S}(g) = (−1)^{deg f · deg g} · N_{V(g)/S}(f)` for monic `f` and `g`. The sign is the
  tame symbol at `∞`, where `div f = V(f) − deg f · ∞`. It comes from Mathlib's
  `resultant_comm`.
* **`nm_baseChange`**: compatibility of `N_{V(f)/S}(g)` with every base change `R → R'`.
* **`effTrans_symbol`**: Deligne's relation (6.1.2), `⟨χℓ, m⟩ = χ(div m)⟨ℓ, m⟩` for
  `χ = f'/f` (with `χ(∞) = 1`). It is stated in cross-multiplied form, valid for **every**
  `m = g`, with no unit hypothesis.
* **`symmetry_sign`**: on `⟨L, L⟩` for `L = 𝒪(V(f)) ≅ 𝒪(d·∞)`, the symmetry
  `⟨ℓ, ℓ'⟩ ↦ ⟨ℓ', ℓ⟩` is multiplication by `(−1)^{deg L}`:
  `N_{V(f')}(f) = (−1)^d · N_{V(f)}(f')` for `f`, `f'` monic of the same degree `d`
  (Deligne §6.2).

**Reuse.** This is the analogue, for `ℙ¹` over any base, of the Weierstrass-family files
`Mumford/UniversalWeierstrass/WeilReciprocity.lean` and `EffectiveSymbols.lean`. Those prove
reciprocity directly with explicit bases. Here the resultant does the work, through Mathlib's
`Polynomial.resultant` API (`resultant_comm`, `resultant_eq_prod_eval`, `resultant_map_map`).
-/

noncomputable section

open Polynomial Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### The divisor `V(f)` of a monic polynomial -/

lemma hasRank_adjoinRoot {f : R[X]} (hf : f.Monic) :
    HasRank (R := R) (AdjoinRoot f) f.natDegree := by
  haveI : Module.Free R (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasis' hf).basis
  haveI : Module.Finite R (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasis' hf).basis
  intro p
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
  have := congrFun (rankAtStalk_eq_finrank_of_free (R := R) (M := AdjoinRoot f)) p
  rw [this, Pi.natCast_apply, Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hf).basis,
    Fintype.card_fin]
  rfl

/-- **The relative divisor `V(f) ⊂ 𝔸¹_S`** of a monic polynomial. -/
def EffDiv.ofMonic (f : R[X]) (hf : f.Monic) : EffDiv R R[X] where
  f := f
  reg := hf.isRegular.left
  deg := f.natDegree
  fin := show Module.Finite R (AdjoinRoot f) from .of_basis (AdjoinRoot.powerBasis' hf).basis
  proj := show Module.Projective R (AdjoinRoot f) from
    haveI : Module.Free R (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasis' hf).basis
    inferInstance
  rank := hasRank_adjoinRoot hf

lemma EffDiv.ext' {D D' : EffDiv R R[X]} (hf : D.f = D'.f) (hd : D.deg = D'.deg) : D = D' := by
  cases D; cases D'; cases hf; cases hd; rfl

/-- The matrix of multiplication by `g` on `R[X]/(f)` in the basis `1, X, …, X^{m-1}`. -/
def normMatrix (f g : R[X]) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => ((g * X ^ (j : ℕ)) %ₘ f).coeff i

/-- `N_{V(f)/S}(g)` is the determinant of `normMatrix`. -/
theorem nm_ofMonic_eq_det (f : R[X]) (hf : f.Monic) (g : R[X]) :
    (EffDiv.ofMonic f hf).nm g = (normMatrix f g f.natDegree).det := by
  have h1 := Nm_eq_algebraNorm (EffDiv.ofMonic f hf).rank (AdjoinRoot.powerBasis' hf).basis
    (Ideal.Quotient.mk _ g)
  rw [EffDiv.nm, h1]
  show Algebra.norm R (AdjoinRoot.mk f g) = _
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hf).basis]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, (AdjoinRoot.powerBasis' hf).basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  change (AdjoinRoot.powerBasisAux' hf).repr _ i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul,
    AdjoinRoot.modByMonicHom_mk]
  rfl

lemma det_map_ringHom {S : Type*} [CommRing S] (φ : R →+* S) {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (M.map φ).det = φ M.det := (RingHom.map_det φ M).symm

theorem normMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X]) (hf : f.Monic)
    (m : ℕ) : normMatrix (f.map φ) (g.map φ) m = (normMatrix f g m).map φ := by
  ext i j
  simp only [normMatrix, Matrix.of_apply, Matrix.map_apply]
  rw [← Polynomial.map_X (f := φ), ← Polynomial.map_pow, ← Polynomial.map_mul,
    ← map_modByMonic φ hf, coeff_map]

/-! ### Split polynomials -/

theorem ofMonic_mul (f₁ f₂ : R[X]) (h₁ : f₁.Monic) (h₂ : f₂.Monic) :
    EffDiv.ofMonic (f₁ * f₂) (h₁.mul h₂) = (EffDiv.ofMonic f₁ h₁).add (EffDiv.ofMonic f₂ h₂) := by
  refine EffDiv.ext' rfl ?_
  change (f₁ * f₂).natDegree = f₂.natDegree + f₁.natDegree
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Polynomial.natDegree_of_subsingleton]
  · rw [h₁.natDegree_mul h₂, add_comm]

/-- The linear case `N_{V(X − a)/S}(g) = g(a)`. -/
theorem nm_X_sub_C (a : R) (g : R[X]) :
    (EffDiv.ofMonic (X - C a) (monic_X_sub_C a)).nm g = g.eval a := by
  nontriviality R
  rw [nm_ofMonic_eq_det]
  have hd : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  have : ∀ (m : ℕ) (hm : m = 1), (normMatrix (X - C a) g m).det = g.eval a := by
    rintro m rfl
    rw [Matrix.det_fin_one, normMatrix, Matrix.of_apply]
    simp [modByMonic_X_sub_C_eq_C_eval]
  exact this _ hd

/-- **`N_{V(∏(X − aᵢ))/S}(g) = ∏ g(aᵢ)`**, from additivity in the divisor. -/
theorem nm_prod_X_sub_C (s : Multiset R) (g : R[X]) :
    ∀ (f : R[X]) (hf : f.Monic), f = (s.map fun a => X - C a).prod →
      (EffDiv.ofMonic f hf).nm g = (s.map g.eval).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro f hf hfs
    simp only [Multiset.map_zero, Multiset.prod_zero] at hfs ⊢
    subst hfs
    rw [nm_ofMonic_eq_det]
    have : (1 : R[X]).natDegree = 0 := natDegree_one
    have h0 : ∀ (m : ℕ) (hm : m = 0), (normMatrix 1 g m).det = 1 := by
      rintro m rfl; exact Matrix.det_isEmpty
    exact h0 _ this
  | cons a s ih =>
    intro f hf hfs
    simp only [Multiset.map_cons, Multiset.prod_cons] at hfs ⊢
    subst hfs
    have hrest : (s.map fun a => X - C a).prod.Monic := monic_multiset_prod_of_monic _ _
      (fun a _ => monic_X_sub_C a)
    rw [show EffDiv.ofMonic _ hf = EffDiv.ofMonic _ ((monic_X_sub_C a).mul hrest) from rfl,
      ofMonic_mul _ _ (monic_X_sub_C a) hrest, EffDiv.nm_add, nm_X_sub_C, ih _ hrest rfl]

/-! ### The norm is the resultant -/

/-- **`N_{V(f)/S}(g) = Res(f, g)`** for monic `f` and `deg g ≤ n`. -/
theorem det_normMatrix_eq_resultant (f : R[X]) :
    ∀ (hf : f.Monic) (g : R[X]) (n : ℕ), g.natDegree ≤ n →
      (normMatrix f g f.natDegree).det = resultant f g f.natDegree n := by
  induction f using induction_of_Splits_of_injective_of_surjective with
  | Splits K f hsplit =>
    intro hf g n hg
    rw [← nm_ofMonic_eq_det f hf g, nm_prod_X_sub_C f.roots g f hf (hsplit.eq_prod_roots_of_monic hf),
      resultant_eq_prod_eval f g n hg hsplit, hf.leadingCoeff, one_pow, one_mul]
  | injective R S φ hφ f IH =>
    intro hf g n hg
    apply hφ
    have hfm : (f.map φ).Monic := hf.map φ
    have hdeg : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
    have := IH hfm (g.map φ) n (natDegree_map_le.trans hg)
    rw [hdeg, normMatrix_map φ f g hf, resultant_map_map, det_map_ringHom] at this
    exact this
  | surjective R S φ hφ f IH =>
    intro hf g n hg
    obtain ⟨f', hf'map, hf'deg, hf'monic⟩ :=
      lifts_and_natDegree_eq_and_monic (Polynomial.map_surjective φ hφ f) hf
    obtain ⟨g', hg'map, hg'deg⟩ :=
      Polynomial.mem_lifts_and_degree_eq (Polynomial.map_surjective φ hφ g)
    have hg'n : g'.natDegree ≤ n := by
      rw [natDegree_eq_natDegree hg'deg]; exact hg
    have := IH f' hf'monic g' n hg'n
    have hd : (map φ f').natDegree = f'.natDegree := by rw [hf'map, hf'deg]
    rw [← hf'map, ← hg'map, hd, normMatrix_map φ f' g' hf'monic, resultant_map_map,
      det_map_ringHom, this]

theorem nm_ofMonic_eq_resultant (f : R[X]) (hf : f.Monic) (g : R[X]) (n : ℕ) (hg : g.natDegree ≤ n) :
    (EffDiv.ofMonic f hf).nm g = resultant f g f.natDegree n := by
  rw [nm_ofMonic_eq_det, det_normMatrix_eq_resultant f hf g n hg]

/-! ### Weil reciprocity and base change -/

/-- **Weil reciprocity on `ℙ¹_S`** (norm convention):
`N_{V(f)/S}(g) = (−1)^{deg f · deg g} · N_{V(g)/S}(f)`. -/
theorem weil_reciprocity (f g : R[X]) (hf : f.Monic) (hg : g.Monic) :
    (EffDiv.ofMonic f hf).nm g =
      (-1) ^ (f.natDegree * g.natDegree) * (EffDiv.ofMonic g hg).nm f := by
  rw [nm_ofMonic_eq_resultant f hf g _ le_rfl, nm_ofMonic_eq_resultant g hg f _ le_rfl,
    resultant_comm]

/-- **Base change**: `N_{V(f)/S}(g)` is compatible with every `R → R'`. -/
theorem nm_baseChange {S : Type*} [CommRing S] (φ : R →+* S) (f g : R[X]) (hf : f.Monic) :
    (EffDiv.ofMonic (f.map φ) (hf.map φ)).nm (g.map φ) = φ ((EffDiv.ofMonic f hf).nm g) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  rw [nm_ofMonic_eq_det, nm_ofMonic_eq_det, hf.natDegree_map φ, normMatrix_map φ f g hf,
    det_map_ringHom]

/-! ### Deligne's symbols on `𝔸¹_S`: the relation (6.1.2) and the symmetry sign -/

variable (f f' : R[X]) (hf : f.Monic) (hf' : f'.Monic)

/-- The identification `⟨𝒪(V f), 𝒪⟩ ≃ ⟨𝒪(V f'), 𝒪⟩` induced by `χ = f'/f`, with `χ(∞) = 1`.
It sends `⟨f, 1⟩ ↦ ⟨f', 1⟩`. -/
def effTrans : (EffDiv.ofMonic f hf).pairing R[X] ≃ₗ[R] (EffDiv.ofMonic f' hf').pairing R[X] :=
  ((EffDiv.ofMonic f hf).pairingFrame (LinearEquiv.refl R[X] R[X])).symm.trans
    ((EffDiv.ofMonic f' hf').pairingFrame (LinearEquiv.refl R[X] R[X]))

theorem effTrans_one :
    effTrans f f' hf hf' ((EffDiv.ofMonic f hf).pairingOf (1 : R[X])) =
      (EffDiv.ofMonic f' hf').pairingOf (1 : R[X]) := by
  have h1 : (EffDiv.ofMonic f hf).pairingOf (1 : R[X]) =
      (EffDiv.ofMonic f hf).pairingFrame (LinearEquiv.refl R[X] R[X]) 1 := by
    rw [EffDiv.pairingFrame_apply, one_smul]; rfl
  have h2 : (EffDiv.ofMonic f' hf').pairingOf (1 : R[X]) =
      (EffDiv.ofMonic f' hf').pairingFrame (LinearEquiv.refl R[X] R[X]) 1 := by
    rw [EffDiv.pairingFrame_apply, one_smul]; rfl
  rw [effTrans, LinearEquiv.trans_apply, h1, LinearEquiv.symm_apply_apply, h2]

set_option maxHeartbeats 2000000 in
/-- **Deligne's relation (6.1.2)** on `𝔸¹_S`, cross-multiplied. Let `f`, `f'` be monic of the
same degree and `χ = f'/f`. The relation `⟨f', g⟩ = χ(div g) · ⟨f, g⟩`, with
`χ(div g) = N_g(f') / N_g(f)`, holds in the form `N_g(f') · T⟨f, g⟩ = N_g(f) · ⟨f', g⟩` for
**every** monic `g`. -/
theorem effTrans_symbol (hdeg : f.natDegree = f'.natDegree) (g : R[X]) (hg : g.Monic) :
    (EffDiv.ofMonic g hg).nm f' • effTrans f f' hf hf' ((EffDiv.ofMonic f hf).pairingOf g) =
      (EffDiv.ofMonic g hg).nm f • (EffDiv.ofMonic f' hf').pairingOf g := by
  rw [(EffDiv.ofMonic f hf).pairingOf_eq (LinearEquiv.refl R[X] R[X]) g,
    (EffDiv.ofMonic f' hf').pairingOf_eq (LinearEquiv.refl R[X] R[X]) g, LinearEquiv.map_smul]
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  rw [effTrans_one, smul_smul, smul_smul, weil_reciprocity g f' hg hf', weil_reciprocity g f hg hf,
    hdeg]
  ring_nf

/-- **The symmetry sign** (Deligne §6.2). For `f`, `f'` monic of degree `d`, the symbols
`⟨f, f'⟩ = N_{V(f)}(f')` and `⟨f', f⟩ = N_{V(f')}(f)` of `⟨L, L⟩` (`L = 𝒪(V f) ≅ 𝒪(d·∞)`)
differ by `(−1)^d = (−1)^{deg L}`. -/
theorem symmetry_sign (d : ℕ) (hd : f.natDegree = d) (hd' : f'.natDegree = d) :
    (EffDiv.ofMonic f' hf').nm f = (-1) ^ d * (EffDiv.ofMonic f hf).nm f' := by
  rw [weil_reciprocity f' f hf' hf, hd, hd']
  congr 1
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_one_pow, (h.mul_left d).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

end ArithCoh.Deligne
