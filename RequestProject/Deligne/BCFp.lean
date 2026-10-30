import RequestProject.Deligne.BCStep
import RequestProject.Deligne.Remodel

/-!
# Fibre-product models of isomorphic windows; changing the models of a generic step (worker E, MT7b)

**General** (any commutative ring, any modules).

* `fpEquivOf`, `fpEquivOf_D`, `fpEquivOf_U0`, `hf_of`: a model `P` of `C` with an isomorphism
  `e₁ : P¹ ≃ Rᵏ` is isomorphic, compatibly with all model maps, to the fibre-product model of
  the transported window `f = u₁ ∘ e₁⁻¹`. In particular `S ⊗ fpP0 ≃ fpP0_S` whenever `S ⊗ fpP0`
  is a model (flat Čech terms, `IsQIso.baseChange_of_flat`).
* `gStep_symm_changeB`, `gStep_symm_changeB'`: replacing the end models of `gStep` composes with
  `modelIso`.
* `gStep_compIso`: `gStep` is unchanged when all models are composed with isomorphisms of the
  target complexes (`modelIso_compIso`).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

section FpOf
variable {R : Type u} [CommRing R] {P0 P1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {d : P0 →ₗ[R] P1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {k : ℕ}

/-- The map of a model into the fibre-product model of an isomorphic window. -/
def fpMapOf (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R)) (f : (Fin k → R) →ₗ[R] C1)
    (hfe : f ∘ₗ e1.toLinearMap = u1) : P0 →ₗ[R] fpP0 dC f :=
  LinearMap.codRestrict _ (LinearMap.prod (e1.toLinearMap ∘ₗ d) u0) (fun x => by
    simp only [fpP0, LinearMap.mem_ker, coneOut_apply, sub_eq_zero]
    show f (e1.toLinearMap (d x)) = dC (u0 x)
    rw [← LinearMap.comp_apply f e1.toLinearMap, hfe]
    exact hu.comm x)

lemma fpMapOf_bijective (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R))
    (f : (Fin k → R) →ₗ[R] C1) (hfe : f ∘ₗ e1.toLinearMap = u1) :
    Function.Bijective (fpMapOf hu e1 f hfe) := by
  refine ⟨fun x y h => hu.inj ?_, fun z => ?_⟩
  · have h' : ((e1 (d x), u0 x) : (Fin k → R) × C0) = (e1 (d y), u0 y) := congrArg Subtype.val h
    show (d x, u0 x) = (d y, u0 y)
    have h1 : e1 (d x) = e1 (d y) := congrArg Prod.fst h'
    have h2 : u0 x = u0 y := congrArg Prod.snd h'
    rw [e1.injective h1, h2]
  · obtain ⟨⟨y, c⟩, hz⟩ := z
    have h0 : coneOut dC u1 (e1.symm y, c) = 0 := by
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at hz ⊢
      rw [← hfe, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hz
    obtain ⟨x, hx⟩ := (hu.exact _).mp h0
    refine ⟨x, Subtype.ext ?_⟩
    have h1 : d x = e1.symm y := congrArg Prod.fst hx
    have h2 : u0 x = c := congrArg Prod.snd hx
    show (e1 (d x), u0 x) = (y, c)
    rw [h1, h2, LinearEquiv.apply_symm_apply]

/-- **A model is isomorphic to the fibre-product model** of the transported window. -/
def fpEquivOf (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R)) (f : (Fin k → R) →ₗ[R] C1)
    (hfe : f ∘ₗ e1.toLinearMap = u1) : P0 ≃ₗ[R] fpP0 dC f :=
  LinearEquiv.ofBijective _ (fpMapOf_bijective hu e1 f hfe)

lemma fpEquivOf_D (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R))
    (f : (Fin k → R) →ₗ[R] C1) (hfe : f ∘ₗ e1.toLinearMap = u1) :
    e1.toLinearMap ∘ₗ d = fpD dC f ∘ₗ (fpEquivOf hu e1 f hfe).toLinearMap := rfl

lemma fpEquivOf_U0 (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R))
    (f : (Fin k → R) →ₗ[R] C1) (hfe : f ∘ₗ e1.toLinearMap = u1) :
    fpU0 dC f ∘ₗ (fpEquivOf hu e1 f hfe).toLinearMap = u0 := rfl

lemma fpEquivOf_apply (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R))
    (f : (Fin k → R) →ₗ[R] C1) (hfe : f ∘ₗ e1.toLinearMap = u1) (x : P0) :
    ((fpEquivOf hu e1 f hfe x : fpP0 dC f) : (Fin k → R) × C0) = (e1 (d x), u0 x) := rfl

/-- The window of the fibre-product model spans whenever some model with that window exists. -/
lemma hf_of (hu : IsQIso d dC u0 u1) (e1 : P1 ≃ₗ[R] (Fin k → R)) (f : (Fin k → R) →ₗ[R] C1)
    (hfe : f ∘ₗ e1.toLinearMap = u1) : ∀ z, ∃ y c, z = f y - dC c := fun z => by
  obtain ⟨⟨y, c⟩, h⟩ := hu.surj z
  refine ⟨e1 y, c, ?_⟩
  rw [← h, coneOut_apply, ← hfe]
  rfl

end FpOf

section GStepMore
variable {R : Type u} [CommRing R] [Nontrivial R]
  {Q0 Q1 C0 C1 F0 F1 F0' F1' C0' C1' P0' P1' V T : Type u}
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1] [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup F0] [Module R F0] [AddCommGroup F1] [Module R F1]
  [AddCommGroup F0'] [Module R F0'] [AddCommGroup F1'] [Module R F1'] [AddCommGroup C0']
  [Module R C0'] [AddCommGroup C1'] [Module R C1'] [AddCommGroup P0'] [Module R P0']
  [AddCommGroup P1'] [Module R P1'] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R F0'] [Module.Projective R F0'] [Module.Finite R F1'] [Module.Projective R F1']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R V] [Module.Projective R V] [Module.Finite R T] [Module.Projective R T]
  {dQ : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {q0m : Q0 →ₗ[R] C0} {q1m : Q1 →ₗ[R] C1}
  {dF : F0 →ₗ[R] F1} {a0m : F0 →ₗ[R] C0} {a1m : F1 →ₗ[R] C1}
  {dF' : F0' →ₗ[R] F1'} {dC' : C0' →ₗ[R] C1'} {a0m' : F0' →ₗ[R] C0'} {a1m' : F1' →ₗ[R] C1'}
  {dP' : P0' →ₗ[R] P1'} {p0m : P0' →ₗ[R] C0'} {p1m : P1' →ₗ[R] C1'}
  {i0 : F0' →ₗ[R] F0} {π0 : F0 →ₗ[R] V} {i1 : F1' →ₗ[R] F1} {π1 : F1 →ₗ[R] T}
  {q0 q1 r k v p0 p1 : ℕ}


/-- **Changing the model `Q` of `C(B)`** composes the step with `modelIso`. -/
theorem gStep_symm_changeB {Q0' Q1' : Type u} [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1']
    [Module R Q1'] [Module.Finite R Q0'] [Module.Projective R Q0'] [Module.Finite R Q1']
    [Module.Projective R Q1'] {dQ' : Q0' →ₗ[R] Q1'} {q0m' : Q0' →ₗ[R] C0} {q1m' : Q1' →ₗ[R] C1}
    {q0' q1' : ℕ} (hB2 : IsQIso dQ' dC q0m' q1m') (hQ0' : HasRank (R := R) Q0' q0')
    (hQ1' : HasRank (R := R) Q1' q1')
    (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (x : detCx (R := R) P0' P1' p0 p1 ⊗[R] ⋀[R]^v V) :
    (gStep hB2 hF hF' hB' h0 h1 hQ0' hQ1' hF0' hV hF1' hT hP0 hP1).symm x =
      modelIso hB hB2 hQ0 hQ1 hQ0' hQ1'
        ((gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm x) := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  simp only [gStep, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [modelIso_symm_apply, modelIso_symm_apply, modelIso_trans]

/-- **Changing the model `P'` of `C(B')`**. -/
theorem gStep_symm_changeB' {P0'' P1'' : Type u} [AddCommGroup P0''] [Module R P0'']
    [AddCommGroup P1''] [Module R P1''] [Module.Finite R P0''] [Module.Projective R P0'']
    [Module.Finite R P1''] [Module.Projective R P1''] {dP'' : P0'' →ₗ[R] P1''}
    {p0m' : P0'' →ₗ[R] C0'} {p1m' : P1'' →ₗ[R] C1'} {p0' p1' : ℕ}
    (hB'2 : IsQIso dP'' dC' p0m' p1m') (hP0' : HasRank (R := R) P0'' p0')
    (hP1' : HasRank (R := R) P1'' p1')
    (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (β : detCx (R := R) P0' P1' p0 p1) (ν : ⋀[R]^v V) :
    (gStep hB hF hF' hB'2 h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0' hP1').symm
        (modelIso hB' hB'2 hP0 hP1 hP0' hP1' β ⊗ₜ ν) =
      (gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm (β ⊗ₜ ν) := by
  rw [gStep_symm_tmul, gStep_symm_tmul, modelIso_trans]

/-- **`gStep` is unchanged by isomorphisms of the two target complexes.** -/
theorem gStep_compIso {D0 D1 D0' D1' : Type u} [AddCommGroup D0] [Module R D0] [AddCommGroup D1]
    [Module R D1] [AddCommGroup D0'] [Module R D0'] [AddCommGroup D1'] [Module R D1']
    {dD : D0 →ₗ[R] D1} {dD' : D0' →ₗ[R] D1'} (c0 : C0 ≃ₗ[R] D0) (c1 : C1 ≃ₗ[R] D1)
    (hc : c1.toLinearMap ∘ₗ dC = dD ∘ₗ c0.toLinearMap) (c0' : C0' ≃ₗ[R] D0') (c1' : C1' ≃ₗ[R] D1')
    (hc' : c1'.toLinearMap ∘ₗ dC' = dD' ∘ₗ c0'.toLinearMap)
    (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (x : detCx (R := R) P0' P1' p0 p1 ⊗[R] ⋀[R]^v V) :
    (gStep (hB.comp (isQIso_of_iso c0 c1 hc)) (hF.comp (isQIso_of_iso c0 c1 hc))
      (hF'.comp (isQIso_of_iso c0' c1' hc')) (hB'.comp (isQIso_of_iso c0' c1' hc')) h0 h1 hQ0 hQ1
      hF0' hV hF1' hT hP0 hP1).symm x =
      (gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm x := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
  | add a b ha hb => rw [LinearEquiv.map_add, LinearEquiv.map_add, ha, hb]
  | tmul β ν =>
    rw [gStep_symm_tmul, gStep_symm_tmul, modelIso_compIso hF hB c0 c1 hc,
      modelIso_compIso hB' hF' c0' c1' hc']

end GStepMore

end ArithCoh.Deligne.BC
