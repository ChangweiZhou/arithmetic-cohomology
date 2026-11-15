import RequestProject.FaltingsTalk.X0NModel

/-! # Faltings talk §4, M5(b): the cuspidal divisor of `X₀(N)`, consequences of the package

For `M : X0NArakelovModel Nrm N` let `s = ssCount` (so `12 s = N − 1`, `twelve_ssCount`),
`D = (0) − (∞)` and `D' = s·D + C₀`. Proved:

* `correctedCusp_perp`: `D'` is orthogonal to EVERY vertical prime (the vertical correction).
  At `N` this uses `C₀² = −s log N`. Away from `N` it uses irreducibility of the fibres
  and the repo's fibre-degree theorem.
* `maninDrinfeld`: the class of `D` in the repo's `Pic⁰(X_ℚ)` is torsion, of order dividing
  `N − 1`. It is derived from the Ogg divisor of `Δ(Nz)/Δ(z)` (field `ogg`), not assumed.
* `correctedCusp_sq_zero`: `(D', D') = 0`, by the repo's Faltings–Hriljac radical
  (`faltingsHodge_perp_square_zero_iff`, Theorem 4(c)). Its inputs are passed through: the
  theta datum `T` with H05/H06/H07.
* `cuspDiv_sq`: `(D, D) = −log N / s = −12 log N/(N − 1)`;
* `cusp_intersection`: `(0, ∞) = ((0,0) + (∞,∞))/2 + 6 log N/(N − 1)`;
* `cusp_intersection_omega`: with the repo's adjunction for sections (`FaltingsTheorem5CanonicalSlot`)
  and Atkin–Lehner, `(0, ∞) = −(∞, ω̂) + 6 log N/(N − 1)`.
None of these formulas is stated in the talk. They are what the talk's three inputs give in the
repo's intersection theory.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge ArithCoh.Faltings.HodgeIndex
open scoped Classical BigOperators

namespace ArithCoh.FaltingsTalk.X0NArakelovModel

variable {g : ℕ} {Nrm : FaltingsModuliNormalization g} {N : ℕ} (M : X0NArakelovModel Nrm N)

/-- The cuspidal divisor `(0) − (∞)`. -/
abbrev cuspDiv : RR.Divisor M.X.C₀ := fp M.X M.cusp0 - fp M.X M.cuspInf

/-- The vertically corrected cuspidal divisor `s·((0) − (∞)) + C₀`. -/
abbrev correctedCusp : RR.Divisor M.X.C₀ := (M.ssCount : ℤ) • M.cuspDiv + fp M.X M.C0

theorem deg_cuspDiv : faltingsHodgeDeg M.X M.cuspDiv = 0 := by
  rw [show faltingsHodgeDeg M.X M.cuspDiv = faltingsHodgeDegHom M.X M.cuspDiv from rfl, map_sub]
  change faltingsHodgeDeg M.X _ - faltingsHodgeDeg M.X _ = 0
  rw [M.deg_fp_section _ M.cusp0_section, M.deg_fp_section _ M.cuspInf_section, sub_self]

theorem deg_correctedCusp : faltingsHodgeDeg M.X M.correctedCusp = 0 := by
  rw [show faltingsHodgeDeg M.X M.correctedCusp = faltingsHodgeDegHom M.X M.correctedCusp from rfl,
    map_add, map_zsmul]
  change _ • faltingsHodgeDeg M.X _ + faltingsHodgeDeg M.X _ = 0
  rw [M.deg_cuspDiv, M.deg_fp_vertical _ M.C0_vertical, smul_zero, add_zero]

/-- Away from `N` a vertical prime is a whole (irreducible) fibre, hence orthogonal to every
divisor of degree `0` (repo fibre-degree theorem). -/
theorem pair_vertical_off_N (p : RR.Prime M.X.C₀) (hp : (M.X.C₀.f p.1).asIdeal ≠ ⊥)
    (hpN : (M.X.C₀.f p.1).asIdeal ≠ M.vN.asIdeal) (D : RR.Divisor M.X.C₀)
    (hD : faltingsHodgeDeg M.X D = 0) : M.I.pair (fp M.X p) D = 0 := by
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨(M.X.C₀.f p.1).asIdeal, (M.X.C₀.f p.1).isPrime, hp⟩
  set F := RR.actualRRFibreHodgeInput M.X.C₀ M.X.regular M.X.dim v
  have hc : F.components = {p} := by
    ext q
    rw [F.mem_components, Finset.mem_singleton]
    constructor
    · intro hq
      exact (M.irreducible_off_N p q hp hq.symm hpN).symm
    · rintro rfl; rfl
  have hfib : F.fibre = ((F.multiplicity p : ℕ) : ℤ) • fp M.X p := by
    change faltingsHodgeFibreDivisor M.X.C₀ F.components F.multiplicity = _
    unfold faltingsHodgeFibreDivisor
    rw [hc, Finset.sum_singleton, fp_def]
    ext <;> simp
  have h := faltingsHodgeFibreDegreeActual_holds Nrm M.X v D
  rw [hfib, hD, mul_zero] at h
  have hpos : 0 < F.multiplicity p := F.multiplicity_pos p (by rw [hc]; exact Finset.mem_singleton_self p)
  change M.I.pair _ D = 0 at h
  rw [M.pair_zsmul_left] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' (by exact_mod_cast hpos.ne')
  · exact h'

/-- **The vertical correction**: `s·((0) − (∞)) + C₀ ⟂` every vertical prime. -/
theorem correctedCusp_perp : FaltingsHodgePerp Nrm M.X M.correctedCusp := by
  intro p hp
  change M.I.pair (fp M.X p) M.correctedCusp = 0
  have e1 : M.I.pair (fp M.X M.C0) (fp M.X M.cusp0) = Real.log N := by
    rw [M.I.symm]; exact M.cusp0_C0
  have e2 : M.I.pair (fp M.X M.C0) (fp M.X M.cuspInf) = 0 := by
    rw [M.I.symm]; exact M.cuspInf_C0
  have e3 : M.I.pair (fp M.X M.Cinf) (fp M.X M.cusp0) = 0 := by
    rw [M.I.symm]; exact M.cusp0_Cinf
  have e4 : M.I.pair (fp M.X M.Cinf) (fp M.X M.cuspInf) = Real.log N := by
    rw [M.I.symm]; exact M.cuspInf_Cinf
  by_cases hpN : (M.X.C₀.f p.1).asIdeal = M.vN.asIdeal
  · rcases (M.fibreN_components p).mp hpN with rfl | rfl
    · rw [M.I.add_right, M.pair_zsmul_right, M.I.sub_right, e1, e2, M.C0_self]; push_cast; ring
    · rw [M.I.add_right, M.pair_zsmul_right, M.I.sub_right, e3, e4, M.crossing_symm]; push_cast; ring
  · rw [M.I.add_right, M.pair_zsmul_right, M.pair_vertical_off_N p hp hpN _ M.deg_cuspDiv,
      mul_zero, zero_add, ← M.S_pair]
    apply faltingsHodge_pair_vertical_distinct_places M.S p M.C0 hp M.C0_vertical
    rw [(M.fibreN_components M.C0).mpr (Or.inl rfl)]
    exact hpN

/-- A degree-0 divisor with a positive multiple in the trivial classes has torsion class. -/
theorem cls_torsion_of (D : RR.Divisor M.X.C₀) (hD : faltingsHodgeDeg M.X D = 0) (m : ℕ)
    (hm : 0 < m) (hmem : m • D ∈ faltingsHodgeTrivialClasses Nrm M.X) :
    IsOfFinAddOrder (faltingsHodgeCls Nrm M.X D) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨m, hm, ?_⟩
  unfold faltingsHodgeCls
  rw [dif_pos hD, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  simpa using hmem

theorem vertical_mem_trivial (p : RR.Prime M.X.C₀) (hp : (M.X.C₀.f p.1).asIdeal ≠ ⊥) :
    fp M.X p ∈ faltingsHodgeTrivialClasses Nrm M.X := by
  apply AddSubgroup.subset_closure
  left; right
  exact AddSubgroup.subset_closure ⟨p, hp, rfl⟩

/-- `(N − 1)·((0) − (∞))` lies in the trivial classes (from the Ogg divisor). -/
theorem ogg_mem_trivial :
    (N - 1) • M.cuspDiv ∈ faltingsHodgeTrivialClasses Nrm M.X := by
  obtain ⟨f, hf⟩ := M.ogg
  set E := RR.arakelovPrincipal M.X.C₀ M.X.regular M.X.smooth (Nrm.P ℚ M.X) (Nrm.A ℚ M.X) f
  have hE : E ∈ faltingsHodgeTrivialClasses Nrm M.X :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨f, rfl⟩))
  have hI : includeInfinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) E.2 ∈
      faltingsHodgeTrivialClasses Nrm M.X :=
    AddSubgroup.subset_closure (Or.inr ⟨E.2, rfl⟩)
  have hN1 : 1 ≤ N := (Nat.Prime.one_lt M.prime).le
  have hkey : (N - 1) • M.cuspDiv =
      -(E - includeInfinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) E.2) - (12 : ℤ) • fp M.X M.C0 := by
    have hdec := formalArakelov_decompose (RR.Prime M.X.C₀) (InfinitePlace ℚ) E
    have hfin : includeFinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) E.1 =
        ((N : ℤ) - 1) • (fp M.X M.cuspInf - fp M.X M.cusp0) - (12 : ℤ) • fp M.X M.C0 := by
      rw [hf]; ext <;> simp [includeFinite, fp_def]
    rw [← eq_sub_iff_add_eq] at hdec
    rw [← hdec, hfin, ← natCast_zsmul, Nat.cast_sub hN1, Nat.cast_one]
    simp only [cuspDiv, smul_sub]
    abel
  rw [hkey]
  exact sub_mem (neg_mem (sub_mem hE hI)) (zsmul_mem (M.vertical_mem_trivial _ M.C0_vertical) _)

/-- **Manin–Drinfeld** for the model: `(0) − (∞)` is torsion in `Pic⁰`, order dividing `N − 1`. -/
theorem maninDrinfeld : IsOfFinAddOrder (faltingsHodgeCls Nrm M.X M.cuspDiv) :=
  M.cls_torsion_of _ M.deg_cuspDiv (N - 1) (Nat.sub_pos_of_lt (Nat.Prime.one_lt M.prime))
    M.ogg_mem_trivial

theorem correctedCusp_torsion : IsOfFinAddOrder (faltingsHodgeCls Nrm M.X M.correctedCusp) := by
  refine M.cls_torsion_of _ M.deg_correctedCusp (N - 1) (Nat.sub_pos_of_lt (Nat.Prime.one_lt M.prime)) ?_
  rw [smul_add, smul_comm]
  exact add_mem (zsmul_mem M.ogg_mem_trivial _)
    (nsmul_mem (M.vertical_mem_trivial _ M.C0_vertical) _)

/-- **`(D', D') = 0`** by the repo's Faltings–Hriljac radical (Theorem 4(c)). -/
theorem correctedCusp_sq_zero (T : FaltingsHodgeThetaData Nrm M.X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) :
    M.I.pair M.correctedCusp M.correctedCusp = 0 :=
  (faltingsHodge_perp_square_zero_iff Nrm M.X T h05 h06 h07 _ M.correctedCusp_perp
    M.deg_correctedCusp).mpr M.correctedCusp_torsion

theorem ssCount_pos : 0 < (M.ssCount : ℝ) := by
  have h := M.twelve_ssCount
  have : (13 : ℝ) ≤ N := by
    have h12 := M.one_mod_twelve
    have h2 := (Nat.Prime.two_le M.prime)
    have : 13 ≤ N := by omega
    exact_mod_cast this
  linarith

/-- **The cuspidal self-intersection**: `s · (D, D) = −log N`, i.e. `(D, D) = −12 log N/(N−1)`. -/
theorem cuspDiv_sq (T : FaltingsHodgeThetaData Nrm M.X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) :
    M.I.pair M.cuspDiv M.cuspDiv = -(12 * Real.log N) / (N - 1) := by
  have h0 := M.correctedCusp_sq_zero T h05 h06 h07
  have e1 : M.I.pair M.cuspDiv (fp M.X M.C0) = Real.log N := by
    rw [M.I.sub_left]
    have : M.I.pair (fp M.X M.cuspInf) (fp M.X M.C0) = 0 := M.cuspInf_C0
    rw [this, sub_zero]; exact M.cusp0_C0
  simp only [correctedCusp] at h0
  rw [M.I.add_left, M.I.add_right, M.I.add_right, M.pair_zsmul_left, M.pair_zsmul_right,
    M.pair_zsmul_left, M.pair_zsmul_right, M.I.symm (fp M.X M.C0) M.cuspDiv, e1, M.C0_self] at h0
  push_cast at h0
  have hs := M.ssCount_pos
  have hN : (N : ℝ) - 1 = 12 * M.ssCount := M.twelve_ssCount.symm
  rw [hN]
  have : (M.ssCount : ℝ) * (M.ssCount * M.I.pair M.cuspDiv M.cuspDiv + Real.log N) = 0 := by
    linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hs.ne'
  · field_simp; linarith

/-- **The cusp intersection identity**: `(0,∞) = ((0,0) + (∞,∞))/2 + 6 log N/(N−1)`. -/
theorem cusp_intersection (T : FaltingsHodgeThetaData Nrm M.X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) :
    M.I.pair (fp M.X M.cusp0) (fp M.X M.cuspInf) =
      (M.I.pair (fp M.X M.cusp0) (fp M.X M.cusp0) + M.I.pair (fp M.X M.cuspInf) (fp M.X M.cuspInf)) / 2 +
        6 * Real.log N / (N - 1) := by
  have h := M.cuspDiv_sq T h05 h06 h07
  simp only [cuspDiv] at h
  rw [M.I.sub_left, M.I.sub_right, M.I.sub_right, M.I.symm (fp M.X M.cuspInf) (fp M.X M.cusp0)] at h
  have hN : (0 : ℝ) < N - 1 := by have := M.ssCount_pos; linarith [M.twelve_ssCount]
  field_simp at h ⊢
  linarith

/-- With the repo's section adjunction `(S,S) = −(S, ω̂)` (`FaltingsTheorem5CanonicalSlot`) and
Atkin–Lehner: `(0, ∞) = −(∞, ω̂) + 6 log N/(N − 1)`. -/
theorem cusp_intersection_omega (T : FaltingsHodgeThetaData Nrm M.X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (slot : FaltingsTheorem5CanonicalSlot Nrm M.X) :
    M.I.pair (fp M.X M.cusp0) (fp M.X M.cuspInf) =
      -M.I.pair (fp M.X M.cuspInf) (Nrm.omegaHat ℚ M.X) + 6 * Real.log N / (N - 1) := by
  rw [M.cusp_intersection T h05 h06 h07]
  have a0 := faltingsTheorem5_section_adjunction Nrm M.X slot M.cusp0 M.cusp0_section
  have a1 := faltingsTheorem5_section_adjunction Nrm M.X slot M.cuspInf M.cuspInf_section
  have hal : M.I.pair (fp M.X M.cusp0) (Nrm.omegaHat ℚ M.X) =
      M.I.pair (fp M.X M.cuspInf) (Nrm.omegaHat ℚ M.X) := M.atkinLehner_omega
  change M.I.pair _ _ + M.I.pair _ _ = 0 at a0 a1
  linarith

end ArithCoh.FaltingsTalk.X0NArakelovModel
