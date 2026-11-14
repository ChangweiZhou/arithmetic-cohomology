module

public import RequestProject.Theta.SpinRefine.MarkingTransport
public import RequestProject.Theta.SpinRefine.SubdivideSpin
public import RequestProject.Theta.SpinRefine.WitnessIndep
public import RequestProject.Theta.SpinRefine.SpinAtlasOfSpinData
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAnalyticAtlas

/-!
# Item 3: the spin characteristic of the refined `SpinAtlas` is the original one

* `SpinSqrt.spinLineCoeff_toSpinAtlas`: the spin line coefficient of `Q.toSpinAtlas` **is** the
  gauged cocycle; `SpinSqrt.eq_gauge_of_coeff`: any line cocycle with these coefficients (e.g.
  Jorgenson's `spinCocycle Q.toSpinAtlas`, whose `coeff` is `spinLineCoeff` by definition) equals
  `Q.gauge` (`spinCocycle (spinAtlasOfSpinData hc) = gauge` is `eq_gauge_of_coeff _ rfl`);
* `isSpinWitness_one_of_coeff`: `1` is a spin witness of such a cocycle;
* **`spinQuadratic_transport`**: for a marking loop `γ` of `S` and its subdivision on an adapted
  refinement, `q` of the refined line (any `SpinData` witness) on the subdivided loop equals `q`
  of `(S, c)` (any witness) on `γ`; chain: witness independence on `R.atlas` (3(c)) → gauge
  invariance (J2) → subdivision (3(b)) → witness independence on `S`;
* **`refined_char_eq`**, **`exists_refined_spin_marking`**: the characteristic of the refined
  spin line with the transported marking is the original `ε`, and the period matrix is unchanged.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

theorem SpinSqrt.spinLineCoeff_toSpinAtlas {c : LineCocycle S} (Q : SpinSqrt c) :
    spinLineCoeff Q.toSpinAtlas = Q.gauge.coeff := by
  funext i j z
  by_cases hz : z ∈ (transition S.chart i j).source
  · rw [spinLineCoeff_of_mem _ i j hz, Q.toSpinAtlas_change hz]
  · rw [Q.gauge.coeff_zero i j z hz]
    simp [spinLineCoeff, hz]

/-- **`spinCocycle (spinAtlasOfSpinData hc) = gauge`**, in the form usable without importing
`ForwardJorgensonThetaBridge`: a cocycle whose coefficients are the spin line's is `Q.gauge`. -/
theorem SpinSqrt.eq_gauge_of_coeff {c : LineCocycle S} (Q : SpinSqrt c) (d : LineCocycle S)
    (hd : d.coeff = spinLineCoeff Q.toSpinAtlas) : d = Q.gauge :=
  DiscRefinement.lineCocycle_ext (hd.trans Q.spinLineCoeff_toSpinAtlas)

theorem isSpinWitness_one_of_coeff (P : SpinAtlas S) (d : LineCocycle S)
    (hd : d.coeff = spinLineCoeff P) : IsSpinWitness S d (fun _ _ => 1) := by
  refine ⟨fun i => ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩, fun i j z hz => ?_⟩
  rw [hd, spinLineCoeff_of_mem P i j hz, canonicalCocycle_coeff_of_mem S hz,
    P.square j i ((S.chart i).symm z) ⟨hz.2, (S.chart i).map_target hz.1⟩,
    (S.chart i).right_inv hz.1]
  ring

namespace DiscRefinement

variable [CompactSpace M] [ConnectedSpace M] {R : DiscRefinement S} {n : ℕ}
  {c : LineCocycle S} {h₀ : S.ι → ℂ → ℂ} (hw : IsSpinWitness S c h₀)

/-- **3(b) for one loop.** -/
theorem spinQuadratic_transport (γ : EmbeddedLoop S) (hA : R.AdaptedChain γ.chain n)
    (hc : SpinData S c) (d : LineCocycle R.atlas) (hd : SpinData R.atlas d)
    (hdc : d.coeff = spinLineCoeff (R.spinSqrt hw).toSpinAtlas) :
    spinQuadratic R.atlas d hd (subLoop γ hA).toImmersedLoop =
      spinQuadratic S c hc γ.toImmersedLoop := by
  have h1 := isSpinWitness_one_of_coeff _ d hdc
  rw [spinQuadratic_eq_spinQuadraticOf h1 hd, (R.spinSqrt hw).eq_gauge_of_coeff d hdc,
    ← (R.spinSqrt hw).spinQuadraticOf_gauge, spinQuadratic_eq_spinQuadraticOf hw hc]
  exact spinQuadraticOf_subLoop γ hA c h₀

variable {κ : Type} [Fintype κ] [T2Space M] (m : SymplecticMarking S κ)
  (hA : ∀ i, R.AdaptedChain (m.a i).chain n) (hB : ∀ i, R.AdaptedChain (m.b i).chain n)

/-- **Item 3.** The spin characteristic of the refined spin line `d` (coefficients those of
`(R.spinSqrt hw).toSpinAtlas`, any `SpinData` witness) with respect to the transported marking is
the characteristic of `(S, c, hc)` with respect to `m`. -/
theorem refined_char_eq (hc : SpinData S c) (d : LineCocycle R.atlas) (hd : SpinData R.atlas d)
    (hdc : d.coeff = spinLineCoeff (R.spinSqrt hw).toSpinAtlas) :
    ((fun i => spinQuadratic R.atlas d hd ((transportMarking m hA hB).a i).toImmersedLoop,
      fun i => spinQuadratic R.atlas d hd ((transportMarking m hA hB).b i).toImmersedLoop) :
        HalfChar κ) =
      (fun i => spinQuadratic S c hc (m.a i).toImmersedLoop,
        fun i => spinQuadratic S c hc (m.b i).toImmersedLoop) := by
  simp only [transport_a, transport_b, spinQuadratic_transport hw _ _ hc d hd hdc]

theorem isSpinCharacteristic_transport_iff (hc : SpinData S c) (d : LineCocycle R.atlas)
    (hd : SpinData R.atlas d) (hdc : d.coeff = spinLineCoeff (R.spinSqrt hw).toSpinAtlas)
    (ε : HalfChar κ) :
    IsSpinCharacteristic R.atlas (transportMarking m hA hB) d hd ε ↔
      IsSpinCharacteristic S m c hc ε := by
  unfold IsSpinCharacteristic
  rw [refined_char_eq hw m hA hB hc d hd hdc]

end DiscRefinement

/-- **Item 3, packaged.** On a compact connected Hausdorff `M`, for a spin structure `(c, hc)` and
a symplectic marking `m` of `S`, there are a finite disc refinement `R`, chartwise square roots
`Q` of a witness (hence the `SpinAtlas` `Q.toSpinAtlas` on `R.atlas`) and a marking `m'` of
`R.atlas` by the same loops on `M`, with the same period matrix, such that every spin line `d` of
`R.atlas` with the coefficients of `Q.toSpinAtlas` has, with respect to `m'`, exactly the
characteristic `ε` of `(c, hc)` with respect to `m`. -/
theorem exists_refined_spin_marking [CompactSpace M] [T2Space M] [ConnectedSpace M] {κ : Type}
    [Fintype κ] [DecidableEq κ] (m : SymplecticMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) :
    ∃ (R : DiscRefinement S) (Q : SpinSqrt (R.restrictCocycle c)) (m' : SymplecticMarking R.atlas κ),
      periodMatrix R.atlas m' = periodMatrix S m ∧
      ∀ (d : LineCocycle R.atlas) (hd : SpinData R.atlas d),
        d.coeff = spinLineCoeff Q.toSpinAtlas →
        ∀ ε : HalfChar κ, IsSpinCharacteristic R.atlas m' d hd ε ↔ IsSpinCharacteristic S m c hc ε := by
  obtain ⟨R, n, hA, hB⟩ := DiscRefinement.exists_adapted_marking m
  have hw : IsSpinWitness S c hc.choose := hc.choose_spec
  exact ⟨R, R.spinSqrt hw, DiscRefinement.transportMarking m hA hB,
    DiscRefinement.periodMatrix_transport m hA hB,
    fun d hd hdc ε => DiscRefinement.isSpinCharacteristic_transport_iff hw m hA hB hc d hd hdc ε⟩

end ArithCoh.Theta.SpinRefine
