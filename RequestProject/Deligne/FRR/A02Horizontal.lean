import RequestProject.Deligne.FRR.C01Serre

/-! # A02 at genus one: `ω_{X_K} ≅ O_{X_K}`, horizontal half (worker wF1)

On a curve over a field presented as a `P1Cover` with trace-dual `ω = L_w` (`RR.P1C.OmegaData`):
* `frrA02_h0_unit_pos`: `h⁰(O) ≥ 1` (the section `(1, 1)`), when `A₀` is nontrivial;
* `frrA02_genus_eq`: if `deg ω = 0` then `h⁰(ω) = h⁰(O)` and `h¹(O) = h⁰(O)` (from `frrC01_degL_omega`);
* **`frrA02_exists_omega_section`**: if `deg ω = 0`, `ω` has a nonzero global section.
On FRR's divisor shapes (`Pr →₀ ℤ`, degree `D.sum (a · deg p)` = FRR's `finiteGenericDegree`):
* `frrA02_eq_zero_of_effective`: an effective horizontal divisor of degree `0` vanishes at horizontal primes;
* `frrA02_horizontal_eq`, **`frrA02_exists_principal`**: a rational section `g` of `O(K)` with
  `deg K_K = 0` gives `f = g⁻¹` with `K(p) = ord_p f` at every horizontal `p` (FRR's A02 shape);
* `frrA02_degree_zero_of_genus_one`: `deg K_K = 0` from `fibre_right` and genus one.
OPEN: the rational section `g` on FRR's actual generic fibre (the comparison of FRR's `X_K` cohomology
with a `P1Cover` model, i.e. algebraic Serre duality on `X_K`), and `0 < deg p` for horizontal `p`.
-/

set_option autoImplicit false
noncomputable section
open Module

namespace ArithCoh.Deligne.FRR
universe u

section Curve
variable {k : Type u} [Field k] {C : P1Cover k}

theorem frrA02_h0_unit_pos [Nontrivial C.A0] :
    0 < finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) := by
  haveI := frrC01_h0_finiteDimensional (C.L 1)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨((1 : C.A0), (1 : C.A1)), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, P1Cover.L_cech]
    simp
  · intro h
    have h1 : ((1 : C.A0), (1 : C.A1)) = 0 := congrArg Subtype.val h
    exact one_ne_zero (congrArg Prod.fst h1)

theorem frrA02_genus_eq (Ω : RR.P1C.OmegaData C) (hdeg : C.degL Ω.w = 0) :
    finrank k (LinearMap.ker (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) =
        finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) ∧
      finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) =
        finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) := by
  have hω := frrC01_degL_omega Ω
  have e0 : (C.L 1).eulerChar =
      (finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) : ℤ) -
        finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) :=
    frrC01_eulerChar_eq_finrank _
  have h1 := RR.P1C.p1Cover_finrank_h1_unit_eq_h0_omega Ω
  have h2 : finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) =
      finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) := by omega
  exact ⟨h1.symm.trans h2, h2⟩

theorem frrA02_exists_omega_section [Nontrivial C.A0] (Ω : RR.P1C.OmegaData C)
    (hdeg : C.degL Ω.w = 0) :
    ∃ s : C.A0 × C.A1, cech2 (C.L Ω.w).r0 (C.L Ω.w).r1 s = 0 ∧ s ≠ 0 := by
  have hpos : 0 < finrank k (LinearMap.ker (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) := by
    rw [(frrA02_genus_eq Ω hdeg).1]; exact frrA02_h0_unit_pos
  haveI := frrC01_h0_finiteDimensional (C.L Ω.w)
  obtain ⟨⟨s, hs⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨s, hs, fun h => hne (Subtype.ext h)⟩

end Curve

section Horizontal
variable {Pr : Type*}

theorem frrA02_eq_zero_of_effective (horiz : Pr → Prop) (deg : Pr → ℝ) (E : Pr →₀ ℤ)
    (hpos : ∀ p, horiz p → 0 < deg p) (hvert : ∀ p, ¬ horiz p → deg p = 0)
    (heff : ∀ p, horiz p → 0 ≤ E p) (hsum : E.sum (fun p a => (a : ℝ) * deg p) = 0) :
    ∀ p, horiz p → E p = 0 := by
  classical
  have hnn : ∀ p ∈ E.support, 0 ≤ (E p : ℝ) * deg p := by
    intro p _
    by_cases hp : horiz p
    · exact mul_nonneg (by exact_mod_cast heff p hp) (hpos p hp).le
    · rw [hvert p hp, mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  intro p hp
  by_contra hne
  have h := hz p (Finsupp.mem_support_iff.mpr hne)
  rcases mul_eq_zero.mp h with h | h
  · exact hne (by exact_mod_cast h)
  · exact (hpos p hp).ne' h

theorem frrA02_horizontal_eq (horiz : Pr → Prop) (deg : Pr → ℝ) (Kf ord : Pr →₀ ℤ)
    (hpos : ∀ p, horiz p → 0 < deg p) (hvert : ∀ p, ¬ horiz p → deg p = 0)
    (heff : ∀ p, horiz p → 0 ≤ Kf p + ord p)
    (hK : Kf.sum (fun p a => (a : ℝ) * deg p) = 0)
    (hord : ord.sum (fun p a => (a : ℝ) * deg p) = 0) :
    ∀ p, horiz p → Kf p = (-ord) p := by
  have hsum : (Kf + ord).sum (fun p a => (a : ℝ) * deg p) = 0 := by
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring), hK, hord,
      add_zero]
  have h := frrA02_eq_zero_of_effective horiz deg (Kf + ord) hpos hvert
    (fun p hp => by simpa using heff p hp) hsum
  intro p hp
  have := h p hp
  simp only [Finsupp.add_apply] at this
  simp only [Finsupp.neg_apply]
  omega

/-- **A02 (horizontal half), abstract form.** If `g` is a rational section of `O(K)` on the generic fibre
(`K + div g ≥ 0` at horizontal primes) and `deg K_K = deg div g = 0`, then `f = g⁻¹` has the horizontal
divisor of `K`. -/
theorem frrA02_exists_principal {G : Type*} [Group G] (ordDiv : G → Pr →₀ ℤ)
    (hinv : ∀ g, ordDiv g⁻¹ = -ordDiv g) (horiz : Pr → Prop) (deg : Pr → ℝ) (Kf : Pr →₀ ℤ)
    (hpos : ∀ p, horiz p → 0 < deg p) (hvert : ∀ p, ¬ horiz p → deg p = 0)
    (hK : Kf.sum (fun p a => (a : ℝ) * deg p) = 0) (g : G)
    (heff : ∀ p, horiz p → 0 ≤ Kf p + ordDiv g p)
    (hord : (ordDiv g).sum (fun p a => (a : ℝ) * deg p) = 0) :
    ∃ f : G, ∀ p, horiz p → Kf p = ordDiv f p :=
  ⟨g⁻¹, fun p hp => by
    rw [hinv]; exact frrA02_horizontal_eq horiz deg Kf (ordDiv g) hpos hvert heff hK hord p hp⟩

/-- `deg K_K = 0` from FRR's `fibre_right` formula and `FaltingsModuliHasGenus · 1` at one place `w`. -/
theorem frrA02_degree_zero_of_genus_one (pairKF m S : ℝ) (hm : m ≠ 0)
    (hfr : pairKF = 1 * m * S) (hgen : pairKF = m * (2 * ((1 : ℕ) : ℝ) - 2)) : S = 0 := by
  have h : m * S = 0 := by rw [← one_mul (m * S), ← mul_assoc, ← hfr, hgen]; norm_num
  exact (mul_eq_zero.mp h).resolve_left hm

end Horizontal
