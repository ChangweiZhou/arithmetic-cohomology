import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Monogenic algebras: power basis, Euler's dual basis, perfectness (worker D, MG1)

For a monic `f ∈ B[X]` of degree `n + 1` over **any** commutative ring `B`, `A = B[X]/(f)`:
* `pb`: the power basis `1, r, …, rⁿ` (Mathlib's `AdjoinRoot.powerBasis'`, reindexed);
  `pb_repr_mk`: coordinates of a polynomial of degree `≤ n` are its coefficients.
* `ell`: Euler's functional `ℓ = coeff_{rⁿ}` (`= Tr(·/f'(r))` by Euler; see `MonogenicTrace`).
* `eps j = (divX^[j+1] f)(r)`: the Horner polynomials. **`ell_pow_mul_eps`**: `ℓ(rⁱ εⱼ) = δᵢⱼ`
  (Euler's lemma in dual-basis form). Proved by coefficients; no fields, no fraction rings.
* `delta z = (ℓ(z rⁱ))ᵢ`; **`delta_bijective`**: the trace form is perfect (`delta_eps` and
  Orzech's property). `deltaE` is the resulting isomorphism.
* `pb_repr_map`: a ring map `ψ` that is `φ` on the base and sends `r ↦ s r'` multiplies the
  `i`-th coordinate by `sⁱ`.

Generalizes D4c-3's `cubPhiE`/`cubPhi_eps` (`d = 3`) to every degree. **General.**
-/

noncomputable section
open Polynomial
universe u

namespace ArithCoh.Deligne.Mgc

variable {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ} (hd : f.natDegree = n + 1)

/-- The power basis `1, r, …, rⁿ` of `B[X]/(f)`, indexed by `Fin (n + 1)`. -/
def pb : Module.Basis (Fin (n + 1)) B (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hd)

theorem pb_apply (i : Fin (n + 1)) : pb hf hd i = AdjoinRoot.root f ^ (i : ℕ) := by
  rw [pb, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

theorem pb_repr_mk (p : B[X]) (hp : ∀ m, n + 1 ≤ m → p.coeff m = 0) (i : Fin (n + 1)) :
    (pb hf hd).repr (AdjoinRoot.mk f p) i = p.coeff i := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at hd
  haveI : Nontrivial B := Polynomial.nontrivial_iff.mp (nontrivial_of_ne f 0 hf0)
  have hm : p %ₘ f = p := (Polynomial.modByMonic_eq_self_iff hf).2 (by
    rw [degree_eq_natDegree hf0, hd, degree_lt_iff_coeff_zero]
    exact fun m hm => hp m (by exact_mod_cast hm))
  rw [pb, Module.Basis.repr_reindex_apply]
  change (AdjoinRoot.powerBasisAux' hf).repr _ _ = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk, hm]
  rfl


/-- Euler's functional: the coefficient of `rⁿ` in the power basis. -/
def ell : AdjoinRoot f →ₗ[B] B := (pb hf hd).coord (Fin.last n)

theorem ell_mk (p : B[X]) (hp : ∀ m, n + 1 ≤ m → p.coeff m = 0) :
    ell hf hd (AdjoinRoot.mk f p) = p.coeff n := by
  rw [ell, Module.Basis.coord_apply, pb_repr_mk hf hd p hp]; rfl

/-- `divX^[k]` shifts coefficients by `k`. -/
theorem coeff_divX_iter (p : B[X]) (k l : ℕ) : (divX^[k] p).coeff l = p.coeff (l + k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, coeff_divX]; ring_nf

/-- **Euler's dual basis** `εⱼ = (f / X^{j+1})(r)`, the Horner polynomials of `f`. -/
def eps (j : Fin (n + 1)) : AdjoinRoot f := AdjoinRoot.mk f (divX^[(j : ℕ) + 1] f)

include hd in
theorem coeff_f_gt (k : ℕ) (hk : n + 1 < k) : f.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Euler's lemma, dual-basis form**: `ℓ(rⁱ εⱼ) = δᵢⱼ`. -/
theorem ell_pow_mul_eps (i j : Fin (n + 1)) :
    ell hf hd (AdjoinRoot.root f ^ (i : ℕ) * eps j) = if i = j then 1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hmk : AdjoinRoot.root f ^ (i : ℕ) * eps j =
      AdjoinRoot.mk f (X ^ (i : ℕ) * divX^[(j : ℕ) + 1] f) := by
    rw [eps, map_mul, map_pow, AdjoinRoot.mk_X]
  rw [hmk]
  by_cases hij : (i : ℕ) ≤ j
  · rw [ell_mk hf hd]
    · rw [coeff_X_pow_mul', if_pos (by omega), coeff_divX_iter]
      split_ifs with h
      · subst h; rw [show n - i + (i + 1) = f.natDegree by omega, hf.coeff_natDegree]
      · exact coeff_f_gt hd _ (by have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h'); omega)
    · intro m hm
      rw [coeff_X_pow_mul', if_pos (by omega), coeff_divX_iter]
      exact coeff_f_gt hd _ (by omega)
  · have hz : AdjoinRoot.mk f (X ^ (i : ℕ) * divX^[(j : ℕ) + 1] f) =
        AdjoinRoot.mk f (X ^ (i : ℕ) * divX^[(j : ℕ) + 1] f - X ^ ((i : ℕ) - j - 1) * f) := by
      rw [map_sub, map_mul (AdjoinRoot.mk f) _ f, AdjoinRoot.mk_self, mul_zero, sub_zero]
    have hc : ∀ m, (i : ℕ) ≤ m →
        (X ^ (i : ℕ) * divX^[(j : ℕ) + 1] f - X ^ ((i : ℕ) - j - 1) * f).coeff m = 0 := by
      intro m hm
      rw [coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', if_pos hm, if_pos (by omega),
        coeff_divX_iter, show m - i + (j + 1) = m - (i - j - 1) by omega, sub_self]
    rw [hz, ell_mk hf hd _ (fun m hm => hc m (by omega)), hc n (by omega),
      if_neg (fun h : i = j => hij (by rw [h]))]

/-- The dual coordinates `δ(z)ᵢ = ℓ(z rⁱ)`. -/
def delta : AdjoinRoot f →ₗ[B] (Fin (n + 1) → B) :=
  LinearMap.pi fun i => ell hf hd ∘ₗ LinearMap.mulRight B (AdjoinRoot.root f ^ (i : ℕ))

theorem delta_apply (z : AdjoinRoot f) (i : Fin (n + 1)) :
    delta hf hd z i = ell hf hd (z * AdjoinRoot.root f ^ (i : ℕ)) := rfl

theorem delta_eps (v : Fin (n + 1) → B) : delta hf hd (∑ j, v j • eps j) = v := by
  funext i
  simp only [delta_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  simp_rw [mul_comm (eps _), ell_pow_mul_eps, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

/-- **Perfectness of the trace form**: `δ` is bijective (Euler's dual basis and Orzech). -/
theorem delta_bijective : Function.Bijective (delta hf hd) := by
  have hs : Function.Surjective (delta hf hd) := fun v => ⟨_, delta_eps hf hd v⟩
  have h := OrzechProperty.injective_of_surjective_endomorphism
    (delta hf hd ∘ₗ (pb hf hd).equivFun.symm.toLinearMap)
    (by simpa using hs.comp (pb hf hd).equivFun.symm.surjective)
  refine ⟨fun a b hab => ?_, hs⟩
  have := @h ((pb hf hd).equivFun a) ((pb hf hd).equivFun b) (by simpa using hab)
  simpa using this

/-- `δ` as an isomorphism. -/
def deltaE : AdjoinRoot f ≃ₗ[B] (Fin (n + 1) → B) :=
  LinearEquiv.ofBijective (delta hf hd) (delta_bijective hf hd)


theorem pb_repr_sum (v : Fin (n + 1) → B) (i : Fin (n + 1)) :
    (pb hf hd).repr (∑ j : Fin (n + 1), v j • AdjoinRoot.root f ^ (j : ℕ)) i = v i := by
  have h : (∑ j : Fin (n + 1), v j • AdjoinRoot.root f ^ (j : ℕ)) = (pb hf hd).equivFun.symm v := by
    rw [Module.Basis.equivFun_symm_apply]; simp_rw [pb_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

variable {B' : Type u} [CommRing B'] {f' : B'[X]} (hf' : f'.Monic) (hd' : f'.natDegree = n + 1)

/-- **Coordinates under a twisted map of monogenic algebras**: if `ψ` is `φ` on the base and
sends `r ↦ s r'`, then the `i`-th coordinate is multiplied by `sⁱ`. -/
theorem pb_repr_map (ψ : AdjoinRoot f →+* AdjoinRoot f') (φ : B →+* B') (s : B')
    (hψ : ∀ b, ψ (AdjoinRoot.of f b) = AdjoinRoot.of f' (φ b))
    (hr : ψ (AdjoinRoot.root f) = AdjoinRoot.root f' * AdjoinRoot.of f' s)
    (z : AdjoinRoot f) (i : Fin (n + 1)) :
    (pb hf' hd').repr (ψ z) i = s ^ (i : ℕ) * φ ((pb hf hd).repr z i) := by
  conv_lhs => rw [← (pb hf hd).sum_repr z]
  have : ψ (∑ j, (pb hf hd).repr z j • pb hf hd j) =
      ∑ j : Fin (n + 1), (s ^ (j : ℕ) * φ ((pb hf hd).repr z j)) • AdjoinRoot.root f' ^ (j : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb_apply, Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.algebraMap_eq, map_mul, hψ, map_pow, hr, mul_pow, map_mul, map_pow]
    ring
  rw [this, pb_repr_sum]

end ArithCoh.Deligne.Mgc
