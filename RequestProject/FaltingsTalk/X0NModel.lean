import FaltingsTheorem5
import FaltingsHodgeFibreDegreeHorizontal
import FaltingsPrincipalIsoGerm

/-! # Faltings talk §4, M5(a): a typed hypothesis package for the regular model of `X₀(N)`

Neither the repo nor Mathlib has modular curves as schemes. So `X0NArakelovModel Nrm N` is a
regular semistable arithmetic surface `X/ℤ` (the repo's `FaltingsModuliSurface ℚ`). Its fields
are the structural facts of talk §4, stated on that surface's ACTUAL primes, pairing
(`faltingsModuliPairing Nrm X`) and Arakelov principal divisors. The identification
`X_ℚ ≅ X₀(N)` itself cannot be expressed; any surface with these properties satisfies the
package. Fields and sources:

* **Deligne–Rapoport** (Deligne–Rapoport 1973, V.1; Mazur 1977, II.1). For a prime `N ≡ 1 mod 12`
  the model is regular. At `N` its fibre is reduced, with two components `C₀ ⊇ 0̄`, `C_∞ ⊇ ∞̄`
  (copies of `X₀(1)_{𝔽_N}`). They cross transversally at the supersingular points: `ssCount`
  geometric points, so `(C₀, C_∞) = ssCount · log N`. Away from `N` the fibres are irreducible.
  The cusps `0, ∞` are sections. `∞` meets `C_∞` once and misses `C₀`; `0` the other way round.
  For `N ≢ 1 mod 12` there are supersingular points with `j = 0, 1728`. There the model has
  `A_k` singularities and the minimal regular model has extra components, so the talk's
  "two components" picture is exact only for `N ≡ 1 mod 12`.
* **Δ and Atkin–Lehner (Ogg 1974).** `f = Δ(Nz)/Δ(z)` is a modular function on `X₀(N)`, with
  `div_ℚ f = (N−1)(∞) − (N−1)(0)`. Its `q`-expansion `q^{N−1}·(unit of ℤ[[q]])` gives
  `ord_{C_∞} f = 0`. Atkin–Lehner, `f ∘ w_N = N^{−12}/f`, and `w_N` swaps `C₀, C_∞`, so
  `ord_{C₀} f = −12`. Field `ogg`: the finite part of the actual `div̂ f` is
  `(N−1)(∞ − 0) − 12 C₀`. Field `atkinLehner_omega`: `(0, ω̂) = (∞, ω̂)`, since `w_N` is an
  automorphism of the model and an isometry for `μ_can` that swaps the cusps.
* **Manin–Drinfeld** is NOT a field: it is proved from `ogg` (`X0NCusps.maninDrinfeld`).

Proved here: `fibreN_eq` (the fibre at `N` is `C₀ + C_∞`), `C0_self`, `Cinf_self`, and
`twelve_ssCount`, `12·ssCount = N − 1`. The last one is a nontrivial consistency check of the
fields, from `(div̂ f, C_∞) = 0`. It matches the classical count `ssCount = g + 1` with
`g = (N − 13)/12`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge ArithCoh.Faltings.HodgeIndex
open scoped Classical BigOperators

namespace ArithCoh.FaltingsTalk

/-- The divisor of one prime with multiplicity one. -/
abbrev fp (X : FaltingsModuliSurface ℚ) (p : RR.Prime X.C₀) : RR.Divisor X.C₀ :=
  finitePrime (RR.Prime X.C₀) (InfinitePlace ℚ) p

/-- **The typed hypothesis package for the regular model of `X₀(N)`** (see the module doc for
each field's source). The pairing is the repo's `faltingsModuliPairing Nrm X`. -/
structure X0NArakelovModel {g : ℕ} (Nrm : FaltingsModuliNormalization g) (N : ℕ) where
  X : FaltingsModuliSurface ℚ
  prime : N.Prime
  one_mod_twelve : N % 12 = 1
  vN : HeightOneSpectrum (𝓞 ℚ)
  /-- `vN` is the place `N` (the unique prime of `𝓞 ℚ = ℤ` of norm `N`) -/
  vN_norm : Ideal.absNorm vN.asIdeal = N
  C0 : RR.Prime X.C₀
  Cinf : RR.Prime X.C₀
  C0_ne_Cinf : C0 ≠ Cinf
  /-- (DR) the components of the fibre at `N` are exactly `C₀, C_∞` -/
  fibreN_components : ∀ p : RR.Prime X.C₀,
    (X.C₀.f p.1).asIdeal = vN.asIdeal ↔ p = C0 ∨ p = Cinf
  /-- (DR) the fibre at `N` is reduced -/
  fibreN_reduced : (RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim vN).multiplicity C0 = 1 ∧
    (RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim vN).multiplicity Cinf = 1
  /-- the number of geometric supersingular points in characteristic `N` -/
  ssCount : ℕ
  /-- (DR) transversal crossing at the supersingular points -/
  crossing : (faltingsModuliPairing Nrm X).pair (fp X C0) (fp X Cinf) = ssCount * Real.log N
  /-- (DR) good reduction away from `N`: irreducible fibres -/
  irreducible_off_N : ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal ≠ ⊥ →
    (X.C₀.f p.1).asIdeal = (X.C₀.f q.1).asIdeal → (X.C₀.f p.1).asIdeal ≠ vN.asIdeal → p = q
  cusp0 : RR.Prime X.C₀
  cuspInf : RR.Prime X.C₀
  cusp0_section : FaltingsTheorem5IsSection X cusp0
  cuspInf_section : FaltingsTheorem5IsSection X cuspInf
  /-- (DR) the cusps meet the special fibre at `N` as described -/
  cusp0_C0 : (faltingsModuliPairing Nrm X).pair (fp X cusp0) (fp X C0) = Real.log N
  cusp0_Cinf : (faltingsModuliPairing Nrm X).pair (fp X cusp0) (fp X Cinf) = 0
  cuspInf_Cinf : (faltingsModuliPairing Nrm X).pair (fp X cuspInf) (fp X Cinf) = Real.log N
  cuspInf_C0 : (faltingsModuliPairing Nrm X).pair (fp X cuspInf) (fp X C0) = 0
  /-- (Ogg; Δ and Atkin–Lehner) `div̂ (Δ(Nz)/Δ(z))` has finite part `(N−1)(∞ − 0) − 12 C₀` -/
  ogg : ∃ f : X.C₀.X.functionFieldˣ,
    (RR.arakelovPrincipal X.C₀ X.regular X.smooth (Nrm.P ℚ X) (Nrm.A ℚ X) f).1 =
      ((N : ℤ) - 1) • (Finsupp.single cuspInf 1 - Finsupp.single cusp0 1) -
        (12 : ℤ) • Finsupp.single C0 1
  /-- (Atkin–Lehner) `w_N` swaps the cusps and preserves `ω̂` -/
  atkinLehner_omega : (faltingsModuliPairing Nrm X).pair (fp X cusp0) (Nrm.omegaHat ℚ X) =
    (faltingsModuliPairing Nrm X).pair (fp X cuspInf) (Nrm.omegaHat ℚ X)

namespace X0NArakelovModel

variable {g : ℕ} {Nrm : FaltingsModuliNormalization g} {N : ℕ} (M : X0NArakelovModel Nrm N)

/-- The pairing of the model. -/
abbrev I : AdditiveIntersection (RR.Divisor M.X.C₀) := faltingsModuliPairing Nrm M.X

/-- The repo's d1 pairing interface on the same pairing. -/
abbrev S : ArakelovPairingSpec M.X.C₀ M.X.regular M.X.dim M.X.smooth (Nrm.P ℚ M.X) (Nrm.A ℚ M.X)
    M.X.connected :=
  ArakelovPairingSpec.actual M.X.C₀ M.X.regular M.X.dim M.X.smooth (Nrm.P ℚ M.X) (Nrm.A ℚ M.X)
    M.X.connected

theorem S_pair : M.S.pair = M.I.pair := rfl

theorem vN_ne_bot : M.vN.asIdeal ≠ ⊥ := M.vN.ne_bot

theorem C0_vertical : (M.X.C₀.f M.C0.1).asIdeal ≠ ⊥ := by
  rw [(M.fibreN_components M.C0).mpr (Or.inl rfl)]; exact M.vN_ne_bot

theorem Cinf_vertical : (M.X.C₀.f M.Cinf.1).asIdeal ≠ ⊥ := by
  rw [(M.fibreN_components M.Cinf).mpr (Or.inr rfl)]; exact M.vN_ne_bot

include M in
theorem log_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast Nat.Prime.one_lt M.prime)

theorem fp_def (p : RR.Prime M.X.C₀) : fp M.X p = (Finsupp.single p 1, 0) := rfl

/-- **The fibre at `N` is `C₀ + C_∞`.** -/
theorem fibreN_eq : (RR.actualRRFibreHodgeInput M.X.C₀ M.X.regular M.X.dim M.vN).fibre =
    fp M.X M.C0 + fp M.X M.Cinf := by
  set F := RR.actualRRFibreHodgeInput M.X.C₀ M.X.regular M.X.dim M.vN
  have hc : F.components = {M.C0, M.Cinf} := by
    ext p
    rw [F.mem_components, M.fibreN_components, Finset.mem_insert, Finset.mem_singleton]
  change faltingsHodgeFibreDivisor M.X.C₀ F.components F.multiplicity = _
  unfold faltingsHodgeFibreDivisor
  rw [hc, Finset.sum_pair M.C0_ne_Cinf, M.fibreN_reduced.1, M.fibreN_reduced.2, fp_def, fp_def]
  ext <;> simp

theorem deg_fp_vertical (p : RR.Prime M.X.C₀) (hp : (M.X.C₀.f p.1).asIdeal ≠ ⊥) :
    faltingsHodgeDeg M.X (fp M.X p) = 0 := by
  unfold faltingsHodgeDeg finiteGenericDegree
  rw [fp_def, Finsupp.sum_single_index (by simp), RR.primeGenericDegree_vertical _ _ _ p hp]
  simp

theorem deg_fp_section (p : RR.Prime M.X.C₀) (hp : FaltingsTheorem5IsSection M.X p) :
    faltingsHodgeDeg M.X (fp M.X p) = 1 := by
  unfold faltingsHodgeDeg finiteGenericDegree
  rw [fp_def, Finsupp.sum_single_index (by simp), hp.2.2]
  simp

/-- `(F_N, D) = log N · deg D`, read on `C₀ + C_∞`. -/
theorem pair_fibreN (D : RR.Divisor M.X.C₀) :
    M.I.pair (fp M.X M.C0 + fp M.X M.Cinf) D = Real.log N * faltingsHodgeDeg M.X D := by
  have h := faltingsHodgeFibreDegreeActual_holds Nrm M.X M.vN D
  rw [M.fibreN_eq] at h
  have hn : (Ideal.absNorm M.vN.asIdeal : ℝ) = N := by rw [M.vN_norm]
  rw [h, hn]

theorem crossing' : M.I.pair (fp M.X M.C0) (fp M.X M.Cinf) = M.ssCount * Real.log N := M.crossing

theorem crossing_symm : M.I.pair (fp M.X M.Cinf) (fp M.X M.C0) = M.ssCount * Real.log N := by
  rw [M.I.symm]; exact M.crossing

theorem pair_zsmul_left (n : ℤ) (a b : RR.Divisor M.X.C₀) :
    M.I.pair (n • a) b = n * M.I.pair a b := by
  have := map_zsmul (AddMonoidHom.mk' (fun x => M.I.pair x b) (fun x y => M.I.add_left x y b)) n a
  simpa [zsmul_eq_mul] using this

theorem pair_zsmul_right (n : ℤ) (a b : RR.Divisor M.X.C₀) :
    M.I.pair a (n • b) = n * M.I.pair a b := by
  rw [M.I.symm, pair_zsmul_left, M.I.symm]

/-- `C₀² = −ssCount · log N`. -/
theorem C0_self : M.I.pair (fp M.X M.C0) (fp M.X M.C0) = -(M.ssCount * Real.log N) := by
  have h := M.pair_fibreN (fp M.X M.C0)
  rw [M.deg_fp_vertical _ M.C0_vertical, mul_zero, M.I.add_left, M.crossing_symm] at h
  linarith

/-- `C_∞² = −ssCount · log N`. -/
theorem Cinf_self : M.I.pair (fp M.X M.Cinf) (fp M.X M.Cinf) = -(M.ssCount * Real.log N) := by
  have h := M.pair_fibreN (fp M.X M.Cinf)
  rw [M.deg_fp_vertical _ M.Cinf_vertical, mul_zero, M.I.add_left, M.crossing'] at h
  linarith

/-- **Consistency of the fields: `12 · ssCount = N − 1`**, from `(div̂ f, C_∞) = 0`. -/
theorem twelve_ssCount : 12 * (M.ssCount : ℝ) = N - 1 := by
  obtain ⟨f, hf⟩ := M.ogg
  set D := RR.arakelovPrincipal M.X.C₀ M.X.regular M.X.smooth (Nrm.P ℚ M.X) (Nrm.A ℚ M.X) f
  have h0 := arakelovPrincipal_pair_eq_zero_unconditional M.X.C M.X.regular M.X.dim M.X.smooth
    (Nrm.P ℚ M.X) (Nrm.A ℚ M.X) M.X.connected M.S f (fp M.X M.Cinf)
  have hdec : D = includeFinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) D.1 +
      includeInfinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) D.2 :=
    (formalArakelov_decompose _ _ D).symm
  have hfin : includeFinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) D.1 =
      ((N : ℤ) - 1) • (fp M.X M.cuspInf - fp M.X M.cusp0) - (12 : ℤ) • fp M.X M.C0 := by
    rw [hf]
    ext <;> simp [includeFinite, fp_def]
  have hinf : M.S.pair (includeInfinite (RR.Prime M.X.C₀) (InfinitePlace ℚ) D.2) (fp M.X M.Cinf) = 0 := by
    rw [M.S.symm]
    exact faltingsHodge_pair_vertical_includeInfinite M.S M.Cinf M.Cinf_vertical D.2
  change M.S.pair D (fp M.X M.Cinf) = 0 at h0
  rw [hdec, M.S.add_left, hinf, add_zero, hfin, M.S_pair] at h0
  rw [M.I.sub_left, M.pair_zsmul_left, M.pair_zsmul_left, M.I.sub_left] at h0
  have e1 : M.I.pair (fp M.X M.cuspInf) (fp M.X M.Cinf) = Real.log N := M.cuspInf_Cinf
  have e2 : M.I.pair (fp M.X M.cusp0) (fp M.X M.Cinf) = 0 := M.cusp0_Cinf
  rw [e1, e2, M.crossing'] at h0
  have hl := M.log_pos
  push_cast at h0
  have : (((N : ℝ) - 1) - 12 * M.ssCount) * Real.log N = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hl.ne'

end X0NArakelovModel

end ArithCoh.FaltingsTalk
