import FaltingsHodgeIndexInput                 -- `FaltingsHodgeVerticalSplit`, `FaltingsHodgeAlmostAllIrreducible`
import FaltingsHodgeFibreConnectedDischarge    -- `faltingsHodgeFibreConnected_of_geometricallyIrreducible`
import FaltingsHodgeFibreDegree                -- sibling patch: `faltingsHodgeFD_pair_fibre`
import FaltingsHodgeFibreDegreeHorizontal      -- `faltingsHodgeFibreDegreeActual_holds`
import RequestProject.Deligne.FRR.HodgeVerticalSolve

/-! # `FaltingsHodgeVerticalSplit` from `FaltingsHodgeFibreDegree` and `FaltingsHodgeAlmostAllIrreducible` (worker wF2)

FRR names at gifted-allen 152785fc7 (rr/FaltingsHodgeIndexInput.lean:208).
**`faltingsHodgeVerticalSplit_of_fibreDegree N X F hfd hirr`**: for every fibre input `F`,
`FaltingsHodgeFibreDegree N X F → FaltingsHodgeAlmostAllIrreducible X → FaltingsHodgeVerticalSplit N X F`.
Both premises are already premises of `faltingsHodge_theorem4d` (`hfd`, and `S`/`hS` is exactly
`FaltingsHodgeAlmostAllIrreducible`), so `hsplit` can be dropped there.

Proof (Faltings p.408). Fix `D`, `deg D = 0`, and the finite set `S` of places with reducible fibres.
* At `v ∈ S` (components `Cᵢ`, multiplicities `aᵢ`, `L = log N(v)`): `Mᵢⱼ = (Cᵢ, Cⱼ) = nᵢⱼ L`,
  `Bᵢ = (Cᵢ, D) = βᵢ L` with `nᵢⱼ, βᵢ ∈ ℤ` (FRR `faltingsHodge_pair_vertical_eq_degree`: native
  restriction degrees); `M a = 0` (`faltingsHodge_fibreMatrix_row_zero`); the form vanishes only on
  `ℝ·a` (`faltingsHodge_fibre_square_zero_iff`, connectedness from `X.geomIrred` via the Deligne
  discharge); `a·B = (F_v, D) = L·deg D = 0` (`hfd`). The compiled core
  `ArithCoh.Deligne.FRR.frrHVS_solve_real` gives `m_v > 0`, `z_v ∈ ℤⁿ` with `M z_v = m_v B`.
* `m = Π_{v∈S} m_v`, `z = (m/m_v) z_v` on the components over `v`.
* At a vertical `p` over `v ∈ S`: `(p, mD − Σ z_x x) = m B_p − (m/m_v)(M z_v)_p = 0` (other places
  are orthogonal: `faltingsHodge_pair_vertical_distinct_places`).
* At `p` over `v ∉ S`: `F_v = a_p p`, so `a_p (p, D) = (F_v, D) = 0`; and `(p, x) = 0` for every `x` over `S`.

For the actual fibres `faltingsHodgeVerticalSplit_actual` needs only `hirr` (the fibre degree is
proved, rr/FaltingsHodgeFibreDegreeHorizontal.lean); `faltingsHodge_theorem4d` uses it.

Ported from origin/codex/mumford-branch abac2dc6a (docs/consumer_patches/); proof-level fixes:
`open ArithCoh.Archimedean` added; `faltingsHodgeVS_solve_place` restructured (the one-shot
`refine frrHVS_solve_real` with lambda arguments hit a whnf heartbeat timeout; now the matrix,
vector and the hypotheses are named `let`/`have`s, `rw [hv i] at h` instead of `rw [.., hv i]`
in the goal); in `faltingsHodgeVerticalSplit_of_fibreDegree` `push_cast; ring` →
`simp only [zz, Int.cast_mul, Int.cast_natCast]; ring` (push_cast turned `((M / m : ℕ) : ℝ)` into
a real division), and `hS vp hvS c p (… .mp hc) rfl` parenthesised.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField IsDedekindDomain ArithCoh.Archimedean
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsHodgeVerticalSplitTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

local notation "fp" => finitePrime (RR.Prime X.C₀) (InfinitePlace K)

/-- The finite place under a vertical prime. -/
def faltingsHodgeVSPlace (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    HeightOneSpectrum (𝓞 K) :=
  ⟨(X.C₀.f p.1).asIdeal, (X.C₀.f p.1).isPrime, hp⟩

/-- `(p, (d, 0)) = Σ_q d_q (p, q)`. -/
theorem faltingsHodgeVS_pair_finite (p : RR.Prime X.C₀) (d : RR.Prime X.C₀ →₀ ℤ) :
    (faltingsModuliPairing N X).pair (fp p) (d, 0) =
      d.sum (fun q n => (n : ℝ) * (faltingsModuliPairing N X).pair (fp p) (fp q)) := by
  let I := faltingsModuliPairing N X
  let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (I.pair (fp p)) (I.add_right _)
  have h := ArithCoh.Deligne.FRR.frrHFD_finite_of_primes φ (fun q => I.pair (fp p) (fp q)) 1
    (fun q => (one_mul _).symm) d
  rw [one_mul] at h
  exact h

/-- `(p, D) = β_p(D)·log N(v)` for a vertical `p`, with `β_p(D) = Σ_q D_q deg(O(q)|_p) ∈ ℤ`. -/
theorem faltingsHodgeVS_pair_vertical (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥)
    (D : RR.Divisor X.C₀) :
    (faltingsModuliPairing N X).pair (fp p) D =
      ((D.1.sum fun q n => n * actualRRNativePrimeRestrictionDegree X.C₀ p hp X.regular X.dim q : ℤ) : ℝ) *
        Real.log (Ideal.absNorm (X.C₀.f p.1).asIdeal : ℝ) := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  have hD : D = (D.1, 0) + includeInfinite (RR.Prime X.C₀) (InfinitePlace K) D.2 := by
    refine Prod.ext ?_ ?_ <;> simp [includeInfinite]
  conv_lhs => rw [hD]
  rw [(faltingsModuliPairing N X).add_right,
    show (faltingsModuliPairing N X).pair (fp p) (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) D.2) = 0
      from faltingsHodge_pair_vertical_includeInfinite SA p hp D.2, add_zero,
    faltingsHodgeVS_pair_finite N X]
  simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (faltingsModuliPairing N X).pair (fp p) (fp q) = _ from
    faltingsHodge_pair_vertical_eq_degree SA p q hp]
  ring

/-- **One reducible fibre**: `M z = m B` over the components of `F_v`. -/
theorem faltingsHodgeVS_solve_place
    (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v)
    (hfd : FaltingsHodgeFibreDegree N X F) (D : RR.Divisor X.C₀) (hD : faltingsHodgeDeg X D = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : (F v).components → ℤ, ∀ i : (F v).components,
      ∑ j : (F v).components, (faltingsModuliPairing N X).pair (fp i.1) (fp j.1) * z j =
        m * (faltingsModuliPairing N X).pair (fp i.1) D := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  have hconn := faltingsHodgeFibreConnected_of_geometricallyIrreducible (F v) X.geomIrred
  have hv : ∀ i : (F v).components, (X.C₀.f i.1.1).asIdeal = v.asIdeal :=
    fun i => ((F v).mem_components i.1).mp i.2
  have hL : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
  let L := Real.log (Ideal.absNorm v.asIdeal : ℝ)
  let M : (F v).components → (F v).components → ℝ :=
    fun i j => (faltingsModuliPairing N X).pair (fp i.1) (fp j.1)
  let B : (F v).components → ℝ := fun i => (faltingsModuliPairing N X).pair (fp i.1) D
  let a : (F v).components → ℕ := fun i => (F v).multiplicity i.1
  let Mi : (F v).components → (F v).components → ℤ := fun i j =>
    actualRRNativePrimeRestrictionDegree X.C₀ i.1 ((F v).vertical i) X.regular X.dim j.1
  let bi : (F v).components → ℤ := fun i => D.1.sum fun q n =>
    n * actualRRNativePrimeRestrictionDegree X.C₀ i.1 ((F v).vertical i) X.regular X.dim q
  have hM : ∀ i j, M i j = Mi i j * L := fun i j => by
    have h := faltingsHodge_pair_vertical_eq_degree SA i.1 j.1 ((F v).vertical i)
    rw [hv i] at h
    exact h
  have hB : ∀ i, B i = bi i * L := fun i => by
    have h := faltingsHodgeVS_pair_vertical N X i.1 ((F v).vertical i) D
    rw [hv i] at h
    exact h
  have hrow : ∀ i, ∑ j, M i j * a j = 0 := fun i =>
    faltingsHodge_fibreMatrix_row_zero SA (F v) i
  have hker : ∀ u : (F v).components → ℝ, (∑ i, ∑ j, u i * M i j * u j) = 0 →
      ∃ c : ℝ, ∀ i, u i = c * a i := fun u hu =>
    (faltingsHodge_fibre_square_zero_iff SA (F v) hconn u).mp hu
  have horth : ∑ i, (a i : ℝ) * B i = 0 := by
    have h := hfd v D
    rw [hD, mul_zero, faltingsHodgeFD_pair_fibre N X, ← Finset.sum_coe_sort (F v).components] at h
    exact h
  exact ArithCoh.Deligne.FRR.frrHVS_solve_real M B a L hL Mi bi hM hB
    (fun i j => (faltingsModuliPairing N X).symm _ _)
    (fun i => (F v).multiplicity_pos i.1 i.2) hrow hker horth

/-- **The vertical split** (p.408), from the fibre degree and almost-all irreducibility. -/
theorem faltingsHodgeVerticalSplit_of_fibreDegree
    (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v)
    (hfd : FaltingsHodgeFibreDegree N X F) (hirr : FaltingsHodgeAlmostAllIrreducible X) :
    FaltingsHodgeVerticalSplit N X F := by
  intro D hD
  obtain ⟨S, hS⟩ := hirr
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  let I := faltingsModuliPairing N X
  choose m hm z hz using fun v : S => faltingsHodgeVS_solve_place N X F hfd D hD v.1
  let M : ℕ := ∏ v : S, m v
  have hMpos : 0 < M := Finset.prod_pos fun v _ => hm v
  have hMdvd : ∀ v : S, (M / m v) * m v = M := fun v =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem m (Finset.mem_univ v))
  let zz : FaltingsHodgeVerticalIndex S F → ℤ := fun x => ((M / m x.1 : ℕ) : ℤ) * z x.1 x.2
  refine ⟨M, hMpos, S, zz, fun p hp => ?_⟩
  let vp := faltingsHodgeVSPlace X p hp
  -- expand the left side
  have hexp : I.pair (fp p) (M • D - ∑ x, zz x • fp x.2.1) =
      (M : ℝ) * I.pair (fp p) D - ∑ x, (zz x : ℝ) * I.pair (fp p) (fp x.2.1) := by
    let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (I.pair (fp p)) (I.add_right _)
    change φ (M • D - ∑ x, zz x • fp x.2.1) = _
    rw [map_sub, map_nsmul, nsmul_eq_mul, map_sum]
    refine congrArg (fun t => (M : ℝ) * I.pair (fp p) D - t) ?_
    exact Finset.sum_congr rfl fun x _ => by rw [map_zsmul, zsmul_eq_mul]; rfl
  change I.pair (fp p) (M • D - ∑ x, zz x • fp x.2.1) = 0
  rw [hexp, Fintype.sum_sigma]
  -- terms over places `v' ≠ vp` vanish
  have hoff : ∀ (v' : S) (j : (F v'.1).components), v'.1 ≠ vp →
      I.pair (fp p) (fp j.1) = 0 := fun v' j hne =>
    faltingsHodge_pair_vertical_distinct_places SA p j.1 hp ((F v'.1).vertical j) (by
      rw [((F v'.1).mem_components j.1).mp j.2]
      intro h; exact hne (HeightOneSpectrum.ext h.symm))
  by_cases hvS : vp ∈ S
  · let v0 : S := ⟨vp, hvS⟩
    have hpc : p ∈ (F vp).components := ((F vp).mem_components p).mpr rfl
    rw [Finset.sum_eq_single v0 (fun v' _ hne => Finset.sum_eq_zero fun j _ => by
        rw [hoff v' j (fun h => hne (Subtype.ext h)), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hzv := hz v0 ⟨p, hpc⟩
    have : ∑ j : (F v0.1).components, (zz ⟨v0, j⟩ : ℝ) * I.pair (fp p) (fp j.1) =
        ((M / m v0 : ℕ) : ℝ) * ∑ j : (F v0.1).components, I.pair (fp p) (fp j.1) * z v0 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [zz, Int.cast_mul, Int.cast_natCast]; ring
    rw [this]
    change (M : ℝ) * I.pair (fp p) D - ((M / m v0 : ℕ) : ℝ) *
      ∑ j : (F v0.1).components, I.pair (fp (⟨p, hpc⟩ : (F v0.1).components).1) (fp j.1) * z v0 j = 0
    rw [hzv, ← mul_assoc, ← Nat.cast_mul, hMdvd v0, sub_self]
  · rw [Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun j _ => by
      rw [hoff v' j (fun h => hvS (h ▸ v'.2)), mul_zero], sub_zero]
    -- the fibre over `vp` is `a_p p`
    have hpc : p ∈ (F vp).components := ((F vp).mem_components p).mpr rfl
    have hone : (F vp).components = {p} := by
      ext c
      rw [Finset.mem_singleton]
      exact ⟨fun hc => hS vp hvS c p (((F vp).mem_components c).mp hc) rfl, fun h => h ▸ hpc⟩
    have h := hfd vp D
    rw [hD, mul_zero, faltingsHodgeFD_pair_fibre N X, hone, Finset.sum_singleton] at h
    have ha : (0 : ℝ) < (F vp).multiplicity p := by exact_mod_cast (F vp).multiplicity_pos p hpc
    rw [(mul_eq_zero.mp h).resolve_left ha.ne', mul_zero]

/-- **The vertical split for the actual fibres**, from almost-all irreducibility alone (the fibre
degree is proved: `faltingsHodgeFibreDegreeActual_holds`). -/
theorem faltingsHodgeVerticalSplit_actual (hirr : FaltingsHodgeAlmostAllIrreducible X) :
    FaltingsHodgeVerticalSplit N X (faltingsHodgeActualFibre X) :=
  faltingsHodgeVerticalSplit_of_fibreDegree N X (faltingsHodgeActualFibre X)
    (faltingsHodgeFibreDegreeActual_holds N X) hirr

end ArithCoh.Faltings.HodgeIndex
