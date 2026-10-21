import FaltingsRRSystemComplexMapCompatibility

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Killing a Čech cocycle by a power of a base element

An abstract statement about the existing Čech systems, with no geometry in it.
Let `r : S → T` be a map of Čech systems such that, termwise on nonempty index
sets, `T I` is the `a`-localization of `S I` along `r` in the following two
elementary senses: every element of `T I` becomes, after multiplication by a
power of `a`, the image of an element of `S I`; and the kernel of `r` on `S I`
consists of `a`-power torsion. If the image of a cochain is a coboundary, then
some power of `a` times the cochain is a coboundary.

The finitely many index sets are handled by one uniform exponent, extracted
from monotone exponent statements (`exists_uniform_nat`).
-/

section
noncomputable section

open ArithCoh.CechSys ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- A uniform exponent over a finite family of monotone exponent statements. -/
theorem exists_uniform_nat {J : Type*} [Fintype J] (P : J → ℕ → Prop)
    (hmono : ∀ j n n', n ≤ n' → P j n → P j n') (h : ∀ j, ∃ n, P j n) :
    ∃ N, ∀ j, P j N := by
  choose n hn using h
  exact ⟨Finset.univ.sup n, fun j =>
    hmono j _ _ (Finset.le_sup (Finset.mem_univ j)) (hn j)⟩

universe u v w

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Type w} [CommRing R]
  {S T : System.{u, v, w} ι R}

/-- **Killing a Čech cocycle by a power.** If the restriction `r c` of a cochain
`c` of cardinality `m + 2` is the coboundary of a cochain of cardinality
`m + 1`, then `a ^ N • c` is the coboundary of a cochain of cardinality `m + 1`
in the source system. -/
theorem exists_pow_smul_eq_d_of_image_boundary
    (a : R) (r : CechSystemMap S T) (m : ℕ)
    (hsurj : ∀ I : Finset ι, I.Nonempty → ∀ x : T.M I, ∃ (n : ℕ) (y : S.M I),
      r.app I y = a ^ n • x)
    (hinj : ∀ I : Finset ι, I.Nonempty → ∀ y : S.M I, r.app I y = 0 →
      ∃ n : ℕ, a ^ n • y = 0)
    (c : S.Cochain) (hc : S.Conc (m + 2) c)
    (b : T.Cochain) (hb : T.Conc (m + 1) b) (hcb : r.cochains c = T.d b) :
    ∃ (N : ℕ) (y : S.Cochain), S.Conc (m + 1) y ∧ a ^ N • c = S.d y := by
  classical
  -- lift `a ^ N₁ • b` termwise
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ I : Finset ι, ∃ y : S.M I, r.app I y = a ^ N₁ • b I := by
    refine exists_uniform_nat (fun I n => ∃ y : S.M I, r.app I y = a ^ n • b I) ?_ ?_
    · rintro I n n' hnn' ⟨y, hy⟩
      refine ⟨a ^ (n' - n) • y, ?_⟩
      rw [map_smul, hy, smul_smul, ← pow_add, Nat.sub_add_cancel hnn']
    · intro I
      by_cases hI : I.Nonempty
      · exact hsurj I hI (b I)
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        have hbI : b I = 0 := hb I (by simp [hI0])
        exact ⟨0, 0, by simp [hbI]⟩
  choose y₁ hy₁ using hN₁
  let y₂ : S.Cochain := fun I => if I.card = m + 1 then y₁ I else 0
  have hy₂conc : S.Conc (m + 1) y₂ := fun I hI => by simp [y₂, hI]
  have hry₂ : r.cochains y₂ = a ^ N₁ • b := by
    funext I
    by_cases hI : I.card = m + 1
    · simp only [CechSystemMap.cochains, LinearMap.coe_mk, AddHom.coe_mk, y₂, if_pos hI,
        Pi.smul_apply]
      exact hy₁ I
    · simp only [CechSystemMap.cochains, LinearMap.coe_mk, AddHom.coe_mk, y₂, if_neg hI,
        Pi.smul_apply, map_zero, hb I hI, smul_zero]
  -- the defect `e` dies on restriction
  let e : S.Cochain := a ^ N₁ • c - S.d y₂
  have hre : r.cochains e = 0 := by
    change r.cochains (a ^ N₁ • c - S.d y₂) = 0
    rw [map_sub, map_smul, r.comm_d, hry₂, hcb, map_smul, sub_self]
  -- clear the torsion in `e` uniformly
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ I : Finset ι, a ^ N₂ • e I = 0 := by
    refine exists_uniform_nat (fun I n => a ^ n • e I = 0) ?_ ?_
    · intro I n n' hnn' h
      calc a ^ n' • e I = a ^ (n' - n) • (a ^ n • e I) := by
            rw [smul_smul, ← pow_add, Nat.sub_add_cancel hnn']
        _ = 0 := by rw [h, smul_zero]
    · intro I
      by_cases hI : I.Nonempty
      · apply hinj I hI
        exact congrFun hre I
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        refine ⟨0, ?_⟩
        have hcI : c I = 0 := hc I (by simp [hI0])
        have hdI : S.d y₂ I = 0 := by simp [System.d_apply, hI0]
        have : e I = 0 := by
          change a ^ N₁ • c I - S.d y₂ I = 0
          rw [hcI, hdI, smul_zero, sub_self]
        simp [this]
  refine ⟨N₁ + N₂, a ^ N₂ • y₂, hy₂conc.smul _, ?_⟩
  have he0 : a ^ N₂ • e = 0 := funext hN₂
  have hee : a ^ N₁ • c = e + S.d y₂ := by
    change a ^ N₁ • c = (a ^ N₁ • c - S.d y₂) + S.d y₂
    rw [sub_add_cancel]
  calc a ^ (N₁ + N₂) • c = a ^ N₂ • (a ^ N₁ • c) := by
        rw [smul_smul, ← pow_add, add_comm]
    _ = a ^ N₂ • (e + S.d y₂) := by rw [hee]
    _ = S.d (a ^ N₂ • y₂) := by rw [smul_add, he0, zero_add, map_smul]

end ArithCoh.SerreLambda
