/-
Cauchy–Binet formula (for Faltings §5, Lemma 2).

Summing over order embeddings f : Fin k ↪o Fin n:
  det(A*Y) = Σ_f det(A^f)·det(Y_f),
where A^f_{i,j} = A_{i,f(j)} and Y_f_{i,j} = Y_{f(i),j}.

Proof: expand det via the Leibniz formula and ∏∑→∑∏; for each
E : Fin k → Fin n the inner σ-sum is (∏_i Y_{E(i),i})·det(A^E);
non-injective E give 0 (repeated columns); injective E factor uniquely
as f∘σ, and the σ-sum for fixed f is det(A^f)·det(Y_f).
-/
import Mathlib

open Matrix Finset

theorem cauchyBinet {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    (A * Y).det =
      ∑ f : Fin k ↪o Fin n,
        (A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).det *
        (Y.submatrix (f : Fin k → Fin n) (Equiv.refl _)).det := by
  classical
  rw [Matrix.det_apply]
  simp_rw [Matrix.mul_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      ∏ i : Fin k, ∑ e : Fin n, A (σ i) e * Y e i
      = ∑ E : Fin k → Fin n, ∏ i : Fin k, (A (σ i) (E i) * Y (E i) i) := by
    intro σ
    rw [Fintype.prod_sum]
  simp_rw [hexpand, Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ E : Fin k → Fin n,
      ∑ σ : Equiv.Perm (Fin k), σ.sign * ∏ i : Fin k, (A (σ i) (E i) * Y (E i) i)
      = (∏ i : Fin k, Y (E i) i) * (A.submatrix (Equiv.refl _) E).det := by
    intro E
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (A (σ i) (E i) * Y (E i) i)
        = (∏ i : Fin k, A (σ i) (E i)) * (∏ i : Fin k, Y (E i) i) := by
      intro σ
      rw [Finset.prod_mul_distrib]
    simp_rw [h1, ← Finset.sum_mul]
    congr 1
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Matrix.submatrix_apply]
  simp_rw [hinner]
  -- Reindex E-sum to f-sum.
  have hvanish : ∀ E : Fin k → Fin n, ¬ Function.Injective E →
      (∏ i : Fin k, Y (E i) i) * (A.submatrix (Equiv.refl _) E).det = 0 := by
    intro E hni
    obtain ⟨i, j, hij, heq⟩ := Function.not_injective_iff.mp hni
    have hdet : (A.submatrix (Equiv.refl _) E).det = 0 := by
      rw [← Matrix.det_transpose]
      apply Matrix.det_zero_of_row_eq hij
      intro l
      simp [Matrix.submatrix_apply, heq]
    rw [hdet, mul_zero]
  have hred : ∑ E : Fin k → Fin n, (∏ i, Y (E i) i) * (A.submatrix (Equiv.refl _) E).det
      = ∑ E ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          (∏ i, Y (E i) i) * (A.submatrix (Equiv.refl _) E).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro E _ hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    exact hvanish E hE
  rw [hred]
  -- Key: for fixed f, summing T(f∘σ) over σ gives det(A^f)*det(Y_f).
  have hsigma : ∀ f : Fin k ↪o Fin n,
      ∑ σ : Equiv.Perm (Fin k),
        (∏ i, Y ((f : Fin k → Fin n) (σ i)) i) *
        (A.submatrix (Equiv.refl _) ((f : Fin k → Fin n) ∘ σ)).det
      = (A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).det *
        (Y.submatrix (f : Fin k → Fin n) (Equiv.refl _)).det := by
    intro f
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        (A.submatrix (Equiv.refl _) ((f : Fin k → Fin n) ∘ σ)).det
        = σ.sign * (A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).det := by
      intro σ
      have heq : (A.submatrix (Equiv.refl _) ((f : Fin k → Fin n) ∘ σ))
          = (A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).submatrix
              (Equiv.refl _) σ := by
        ext i j
        simp [Matrix.submatrix_apply, Function.comp_apply]
      rw [heq, ← Matrix.det_transpose, ← Matrix.det_transpose
        (A.submatrix (Equiv.refl _) (f : Fin k → Fin n))]
      have htr : ((A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).submatrix
          (Equiv.refl _) σ).transpose
          = (A.submatrix (Equiv.refl _) (f : Fin k → Fin n)).transpose.submatrix
            σ (Equiv.refl _) := by
        ext i j
        simp [Matrix.submatrix_apply, Matrix.transpose_apply]
      rw [htr, Matrix.det_permute]
    simp_rw [hperm, Finset.sum_mul]
    congr 1
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Matrix.submatrix_apply]
    ring
  -- Transport via the (f,σ) ↔ E bijection.
  -- Every injective E factors uniquely as f∘σ with f strictly monotone.
  -- Key lemma: strictly monotone maps with the same image are equal.
  have hmono_eq : ∀ f1 f2 : Fin k ↪o Fin n,
      Finset.image (f1 : Fin k → Fin n) Finset.univ =
      Finset.image (f2 : Fin k → Fin n) Finset.univ → f1 = f2 := by
    intro f1 f2 himg
    by_contra hne
    have hex : ∃ i : Fin k, f1 i ≠ f2 i := by
      by_contra hall
      push_neg at hall
      exact hne (OrderEmbedding.ext fun i => hall i)
    -- Minimal counterexample
    set S := {m : ℕ | ∃ i : Fin k, i.val = m ∧ f1 i ≠ f2 i} with hS
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i.val, i, rfl, hi⟩
    obtain ⟨i₀, hi₀, hne₀⟩ := (Nat.find_spec hSne)
    have hmin : ∀ m, m < Nat.find hSne → m ∉ S := fun m hm hm' =>
      Nat.find_min hSne hm hm'
    have hm₀ : i₀.val = Nat.find hSne := hi₀
    -- f1 i₀ ∈ image f2
    have h1 : f1 i₀ ∈ Finset.image (f2 : Fin k → Fin n) Finset.univ := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
    -- hj : f2 j = f1 i₀
    -- Show j.val = i₀.val
    have hjval : j.val = i₀.val := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · -- j.val < i₀.val: then f1 j = f2 j, so f1 i₀ = f1 j, contradiction
        have hnotmem : j.val ∉ S := hmin j.val (by rw [← hm₀]; exact hlt)
        simp only [hS, Set.mem_setOf_eq, not_exists] at hnotmem
        have hjeq : f1 j = f2 j := by
          by_contra h
          exact hnotmem j rfl h
        rw [hjeq] at hj
        -- hj : f2 j = f1 i₀, hjeq : f1 j = f2 j, so f1 j = f1 i₀
        have : f1 j = f1 i₀ := by rw [hjeq, hj]
        have : j = i₀ := f1.injective this
        rw [this] at hlt
        exact lt_irrefl _ hlt
      · -- j.val > i₀.val: then f2 i₀ < f2 j = f1 i₀
        have hlt' : i₀ < j := by
          rw [Fin.lt_iff_val_lt_val]
          rw [hm₀]
          exact hgt
        have hmono := f2.strictMono hlt'
        rw [hj] at hmono
        -- hmono : f2 i₀ < f1 i₀
        -- Similarly get f1 i₀ < f2 i₀, contradiction
        have h2 : f2 i₀ ∈ Finset.image (f1 : Fin k → Fin n) Finset.univ := by
          rw [himg]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        -- hk : f1 k = f2 i₀
        have hkval : k.val = i₀.val := by
          by_contra hne''
          rcases lt_or_gt_of_ne hne'' with hlt2 | hgt2
          · have hnotmem : k.val ∉ S := hmin k.val (by rw [← hm₀]; exact hlt2)
            simp only [hS, Set.mem_setOf_eq, not_exists] at hnotmem
            have hkeq : f1 k = f2 k := by
              by_contra h
              exact hnotmem k rfl h
            rw [hkeq] at hk
            have : f2 k = f2 i₀ := by rw [← hkeq, hk]
            have : k = i₀ := f2.injective this
            rw [this] at hlt2
            exact lt_irrefl _ hlt2
          · have hlt'' : i₀ < k := by
              rw [Fin.lt_iff_val_lt_val]
              rw [hm₀]
              exact hgt2
            have hmono2 := f1.strictMono hlt''
            rw [hk] at hmono2
            -- hmono2 : f1 i₀ < f2 i₀, hmono : f2 i₀ < f1 i₀, contradiction
            exact absurd hmono (not_lt_of_gt hmono2)
        -- k.val = i₀.val, so k = i₀, so f1 i₀ = f2 i₀, contradiction
        have : k = i₀ := Fin.ext hkval
        rw [this] at hk
        exact hne₀ (hk.symm.trans hj.symm ▸ rfl)
        -- Actually: hk : f1 k = f2 i₀, k=i₀, so f1 i₀ = f2 i₀
        -- hne₀ : f1 i₀ ≠ f2 i₀, contradiction
    have : j = i₀ := Fin.ext hjval
    rw [this] at hj
    exact hne₀ hj.symm
  have hbij : ∑ E ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
        (∏ i, Y (E i) i) * (A.submatrix (Equiv.refl _) E).det
      = ∑ f : Fin k ↪o Fin n, ∑ σ : Equiv.Perm (Fin k),
          (∏ i, Y ((f : Fin k → Fin n) (σ i)) i) *
          (A.submatrix (Equiv.refl _) ((f : Fin k → Fin n) ∘ σ)).det := by
    classical
    let Φ : (Fin k ↪o Fin n) × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
      fun p => (p.1 : Fin k → Fin n) ∘ p.2
    have hΦ_inj : Function.Injective Φ := by
      intro ⟨f1, σ1⟩ ⟨f2, σ2⟩ h
      simp only [Φ, Function.comp_apply] at h
      have himg : Finset.image (f1 : Fin k → Fin n) Finset.univ =
          Finset.image (f2 : Fin k → Fin n) Finset.univ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨σ2 (σ1.symm i), by rw [← h (σ1.symm i)]; simp⟩
        · rintro ⟨i, rfl⟩
          exact ⟨σ1 (σ2.symm i), by rw [h (σ2.symm i)]; simp⟩
      have hf : f1 = f2 := hmono_eq f1 f2 himg
      subst hf
      have hσ : σ1 = σ2 := by
        ext i
        have hi := h i
        simp at hi
        exact f1.injective hi
      simp [hσ]
    have hΦ_img : Finset.image Φ Finset.univ =
        Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop) := by
      ext E
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨f, σ⟩, rfl⟩
        exact ⟨Finset.mem_univ _, f.injective.comp σ.injective⟩
      · rintro ⟨_, hE⟩
        let J := Finset.image E Finset.univ
        have hJ : J.card = k := by
          rw [Finset.card_image_of_injective _ hE]
          simp
        let f0 : Fin k ↪o J := J.orderEmbOfFin k hJ
        let f : Fin k ↪o Fin n := f0.trans
          ⟨J.subtype, fun a b h => Subtype.ext h, fun {a b} => Iff.rfl⟩
        have hmem : ∀ i, E i ∈ J := fun i => Finset.mem_image_of_mem E (Finset.mem_univ i)
        have hsurj : ∀ i, ∃ j, f j = E i := by
          intro i
          have hbij0 : Function.Bijective f0 := by
            apply Finite.injective_iff_bijective.mp f0.injective
            rw [Fintype.card_fin, Fintype.card_coe, hJ]
          obtain ⟨j, hj⟩ := hbij0.2 ⟨E i, hmem i⟩
          refine ⟨j, ?_⟩
          have hj' : f0 j = ⟨E i, hmem i⟩ := hj
          simp only [f]
          show J.subtype (f0 j) = E i
          rw [hj']
          rfl
        choose g hg using hsurj
        have hg_inj : Function.Injective g := by
          intro a b hab
          have h1 : E a = E b := by rw [← hg a, ← hg b, hab]
          exact hE h1
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        refine ⟨⟨f, σ⟩, ?_⟩
        funext i
        show ((f : Fin k → Fin n) ∘ σ) i = E i
        simp only [Function.comp_apply]
        have hσi : σ i = g i := rfl
        rw [hσi, hg i]
    rw [← hΦ_img, Finset.sum_image]
    · rw [← Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro ⟨f, σ⟩
      rfl
    · intro ⟨f1, σ1⟩ _ ⟨f2, σ2⟩ _ h
      exact hΦ_inj h
  rw [hbij]
  simp_rw [hsigma]
