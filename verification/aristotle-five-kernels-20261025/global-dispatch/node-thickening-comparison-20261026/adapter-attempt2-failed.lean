import Iut.SourceFaithful.Algebra.RootCompletionKernel
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-!
# Finite thickenings of the completed node chart

`R` Noetherian, `I` an ideal, `q : R`, `S = R[X,Y]` (`MvPolynomial (Fin 2) R`, `X = X 0`,
`Y = X 1`), `J = I·S`, `Ŝ = AdicCompletion J S`, `f̂` the image of `XY - q`,
`C = Ŝ ⧸ (f̂)`, `K = I·C`.  For every `r` we construct the canonical `R`-algebra isomorphism
`C ⧸ K^r ≃ₐ[R] (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`, characterize it uniquely, prove compatibility with
the reduction maps, and prove naturality for coefficient/power maps `X ↦ X'^k`, `Y ↦ Y'^k`.

Hypotheses: Noetherianity of `R` (resp. `R'`) is used, through `ker (Ŝ → S ⧸ J^r) = (J Ŝ)^r`
(`ker_evalₐ_eq`).  The requested hypotheses `q ∈ I`, `q' ∈ I'` and `k ≥ 1` turned out to be
unnecessary for the comparison, its uniqueness, the reduction compatibility and the naturality
statements, which are therefore stated without them; `q ∈ I` is used only for the special fibre
`specialFibreEquiv` (`r = 1`).  `I` is an arbitrary ideal (not assumed principal).
-/

noncomputable section

namespace GateAKernels.FiniteThickening

open MvPolynomial

/-! ## The kernel of the level-`n` evaluation of a Noetherian completion -/

section Kernel

variable {A : Type*} [CommRing A] (J : Ideal A)

theorem cauchy_mem_sup (n : ℕ) (a : AdicCompletion.AdicCauchySequence J A)
    (hx : (Ideal.Quotient.mk (J ^ n)) (a n) = 0) (m : ℕ) :
    (a m : A) ∈ J ^ m ⊔ J ^ n := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at hx
  rcases le_total m n with h | h
  · have := a.2 h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    have h2 : (a n : A) ∈ J ^ m := Ideal.pow_le_pow_right h hx
    refine Ideal.mem_sup_left ?_
    simpa using Ideal.add_mem _ this h2
  · have := a.2 h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    refine Ideal.mem_sup_right ?_
    have := Ideal.sub_mem _ hx this
    simpa using this

/-- For `A` Noetherian, the kernel of `Â → A ⧸ J^n` is `J^n Â`. -/
set_option backward.isDefEq.respectTransparency false in
theorem ker_evalₐ_le [IsNoetherianRing A] (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ J n) ≤ (J ^ n).map (algebraMap A (AdicCompletion J A)) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  have hex := AdicCompletion.map_exact (I := J) (f := (J ^ n).subtype) (g := (J ^ n).mkQ)
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
  have hzero : AdicCompletion.map J (J ^ n).mkQ x = 0 := by
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective J A x
    rw [AdicCompletion.evalₐ_mk] at hx
    ext m
    simpa using cauchy_mem_sup J n a hx m
  obtain ⟨y, hy⟩ := (hex x).1 hzero
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite J (↥(J ^ n)) y
  rw [← hy, ← LinearMap.comp_apply, AdicCompletion.ofTensorProduct_naturality,
    LinearMap.comp_apply]
  clear hy hzero hx hex
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      AdicCompletion.ofTensorProduct_tmul]
    change s * AdicCompletion.of J A (m : A) ∈ _
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ m.2)
  | add u v hu hv => rw [map_add, map_add]; exact Ideal.add_mem _ hu hv

/-- For `A` Noetherian: `ker (Â → A ⧸ J^n) = (J Â)^n`. -/
theorem ker_evalₐ_eq [IsNoetherianRing A] (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ J n) =
      (J.map (algebraMap A (AdicCompletion J A))) ^ n := by
  rw [← Ideal.map_pow]
  refine le_antisymm (ker_evalₐ_le J n) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  change AdicCompletion.evalₐ J n (AdicCompletion.of J A a) = 0
  rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
  exact ha

end Kernel

/-! ## The objects -/

section Objects

variable {R : Type*} [CommRing R] (I : Ideal R) (q : R)

/-- `XY - q` in `A[X,Y]`. -/
noncomputable def nodePoly {A : Type*} [CommRing A] (a : A) : MvPolynomial (Fin 2) A :=
  X 0 * X 1 - C a

/-- `J = I·R[X,Y]`. -/
noncomputable def J : Ideal (MvPolynomial (Fin 2) R) := I.map C

/-- `Ŝ`, the `J`-adic completion of `R[X,Y]`. -/
abbrev SHat := AdicCompletion (J I) (MvPolynomial (Fin 2) R)

/-- `f̂`, the image of `XY - q` in `Ŝ`. -/
noncomputable def fHat : SHat I := AdicCompletion.of _ _ (nodePoly q)

/-- `C = Ŝ ⧸ (f̂)`. -/
abbrev CNode := SHat I ⧸ Ideal.span {fHat I q}

/-- `K = I·C`. -/
noncomputable def K : Ideal (CNode I q) := I.map (algebraMap R (CNode I q))

/-- The finite thickening `C ⧸ K^r`. -/
abbrev Thick (r : ℕ) := CNode I q ⧸ (K I q) ^ r

/-- The polynomial thickening `(R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
abbrev PolyThick (r : ℕ) :=
  MvPolynomial (Fin 2) (R ⧸ I ^ r) ⧸ Ideal.span {nodePoly (Ideal.Quotient.mk (I ^ r) q)}

theorem J_pow (r : ℕ) : J I ^ r = (I ^ r).map (C : R →+* MvPolynomial (Fin 2) R) := by
  rw [J, Ideal.map_pow]

theorem K_pow (r : ℕ) : K I q ^ r = (I ^ r).map (algebraMap R (CNode I q)) := by
  rw [K, Ideal.map_pow]

/-- The canonical map `S → C ⧸ K^r`. -/
noncomputable def iotaS (r : ℕ) : MvPolynomial (Fin 2) R →+* Thick I q r :=
  (Ideal.Quotient.mk _).comp ((Ideal.Quotient.mk _).comp (algebraMap _ (SHat I)))

theorem algebraMap_thick (r : ℕ) (a : R) :
    algebraMap R (Thick I q r) a = iotaS I q r (C a) := rfl

/-- The image of `(J Ŝ)^r` in `C` is `K^r`. -/
theorem map_JHat_pow (r : ℕ) :
    ((J I).map (algebraMap _ (SHat I)) ^ r).map (Ideal.Quotient.mk (Ideal.span {fHat I q})) =
      K I q ^ r := by
  rw [← Ideal.map_pow, J_pow, Ideal.map_map, Ideal.map_map, K_pow]
  rfl

/-- `K^r` is the image of `(J Ŝ)^r` under `Ŝ → C` (the ideal comparison of the suggested
route). -/
theorem K_pow_eq_map (r : ℕ) :
    K I q ^ r =
      ((J I).map (algebraMap _ (SHat I)) ^ r).map (Ideal.Quotient.mk (Ideal.span {fHat I q})) :=
  (map_JHat_pow I q r).symm

variable [IsNoetherianRing R]

/-- Every element of `C ⧸ K^r` comes from the polynomial ring `S`. -/
theorem iotaS_surjective (r : ℕ) : Function.Surjective (iotaS I q r) := by
  intro z
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (J I) r x)
  refine ⟨s, ?_⟩
  have hker : x - algebraMap _ (SHat I) s ∈ RingHom.ker (AdicCompletion.evalₐ (J I) r) := by
    rw [RingHom.mem_ker, map_sub]
    change _ - AdicCompletion.evalₐ (J I) r (AdicCompletion.of _ _ s) = 0
    rw [AdicCompletion.evalₐ_of, hs, sub_self]
  rw [ker_evalₐ_eq] at hker
  have hK : Ideal.Quotient.mk (Ideal.span {fHat I q}) (x - algebraMap _ (SHat I) s) ∈
      K I q ^ r := by
    rw [← map_JHat_pow]; exact Ideal.mem_map_of_mem _ hker
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_sub, sub_eq_zero] at hK
  exact hK.symm

/-- Ring maps out of `C ⧸ K^r` are determined by their restriction to `S`. -/
theorem thick_ringHom_ext {T : Type*} [Semiring T] (r : ℕ) {F G : Thick I q r →+* T}
    (h : F.comp (iotaS I q r) = G.comp (iotaS I q r)) : F = G := by
  refine RingHom.ext fun z => ?_
  obtain ⟨s, rfl⟩ := iotaS_surjective I q r z
  exact congrArg (fun H : MvPolynomial (Fin 2) R →+* T => H s) h

/-- Ring maps out of `C ⧸ K^r` are determined by their values on `R`, `X` and `Y`. -/
theorem thick_ringHom_ext' {T : Type*} [CommSemiring T] (r : ℕ) {F G : Thick I q r →+* T}
    (hR : ∀ a : R, F (algebraMap R _ a) = G (algebraMap R _ a))
    (hX : F (iotaS I q r (X 0)) = G (iotaS I q r (X 0)))
    (hY : F (iotaS I q r (X 1)) = G (iotaS I q r (X 1))) : F = G := by
  apply thick_ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a; exact hR a
  · intro i; fin_cases i
    · exact hX
    · exact hY

end Objects

/-! ## The comparison isomorphism -/

theorem lift_span_singleton {A B : Type*} [CommRing A] [Semiring B] (f : A →+* B) {g : A}
    (hg : f g = 0) : ∀ a ∈ Ideal.span {g}, f a = 0 := by
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul, hg, mul_zero]

section Comparison

variable {R : Type*} [CommRing R] (I : Ideal R) (q : R)

/-- `S ⧸ J^r → (R ⧸ I^r)[X,Y]`, reduction of coefficients. -/
noncomputable def polyReduce (r : ℕ) :
    MvPolynomial (Fin 2) R ⧸ J I ^ r →+* MvPolynomial (Fin 2) (R ⧸ I ^ r) :=
  Ideal.Quotient.lift _ (MvPolynomial.map (Ideal.Quotient.mk (I ^ r))) (by
    have : (I ^ r).map (C : R →+* MvPolynomial (Fin 2) R) ≤
        RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk (I ^ r))) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    intro p hp
    rw [J_pow] at hp
    exact this hp)

@[simp] theorem polyReduce_mk (r : ℕ) (s : MvPolynomial (Fin 2) R) :
    polyReduce I r (Ideal.Quotient.mk _ s) = MvPolynomial.map (Ideal.Quotient.mk (I ^ r)) s :=
  rfl

/-- The canonical map `S → (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
noncomputable def polyMk (r : ℕ) : MvPolynomial (Fin 2) R →+* PolyThick I q r :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.map (Ideal.Quotient.mk (I ^ r)))

/-- Completion reduction `Ŝ → S ⧸ J^r → (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
noncomputable def hatReduce (r : ℕ) : SHat I →+* PolyThick I q r :=
  (Ideal.Quotient.mk _).comp ((polyReduce I r).comp (AdicCompletion.evalₐ (J I) r).toRingHom)

theorem hatReduce_apply (r : ℕ) (x : SHat I) :
    hatReduce I q r x = Ideal.Quotient.mk _ (polyReduce I r (AdicCompletion.evalₐ (J I) r x)) :=
  rfl

theorem hatReduce_algebraMap (r : ℕ) (s : MvPolynomial (Fin 2) R) :
    hatReduce I q r (algebraMap _ _ s) = polyMk I q r s := by
  change Ideal.Quotient.mk _ (polyReduce I r (AdicCompletion.evalₐ (J I) r
    (AdicCompletion.of _ _ s))) = _
  rw [AdicCompletion.evalₐ_of, polyReduce_mk]
  rfl

theorem polyMk_nodePoly (r : ℕ) : polyMk I q r (nodePoly q) = 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk (I ^ r)) (nodePoly q)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  convert Ideal.mem_span_singleton_self _ using 1
  simp [nodePoly]

/-- `C → (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
noncomputable def cReduce (r : ℕ) : CNode I q →+* PolyThick I q r :=
  Ideal.Quotient.lift _ (hatReduce I q r) (lift_span_singleton _ (by
    rw [fHat]; exact (hatReduce_algebraMap I q r _).trans (polyMk_nodePoly I q r)))

theorem cReduce_algebraMap (r : ℕ) (a : R) :
    cReduce I q r (algebraMap R _ a) = Ideal.Quotient.mk _ (C (Ideal.Quotient.mk _ a)) :=
  hatReduce_algebraMap I q r (C a) |>.trans (by simp [polyMk])

theorem K_pow_le_ker_cReduce (r : ℕ) : K I q ^ r ≤ RingHom.ker (cReduce I q r) := by
  rw [K_pow, Ideal.map_le_iff_le_comap]
  intro a ha
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  rw [cReduce_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]

/-- **The forward comparison map** `C ⧸ K^r → (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
noncomputable def forward (r : ℕ) : Thick I q r →+* PolyThick I q r :=
  Ideal.Quotient.lift _ (cReduce I q r) (fun _ ha => K_pow_le_ker_cReduce I q r ha)

/-- Completion-reduction formula: the class of `x ∈ Ŝ` goes to the reduction of `x mod J^r`. -/
theorem forward_mk (r : ℕ) (x : SHat I) :
    forward I q r (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (polyReduce I r (AdicCompletion.evalₐ (J I) r x)) :=
  rfl

theorem forward_iotaS (r : ℕ) (s : MvPolynomial (Fin 2) R) :
    forward I q r (iotaS I q r s) = polyMk I q r s :=
  hatReduce_algebraMap I q r s

theorem forward_comp_iotaS (r : ℕ) : (forward I q r).comp (iotaS I q r) = polyMk I q r :=
  RingHom.ext (forward_iotaS I q r)

/-- Coefficient map `R ⧸ I^r → C ⧸ K^r`. -/
noncomputable def coefLift (r : ℕ) : R ⧸ I ^ r →+* Thick I q r :=
  Ideal.Quotient.lift (I ^ r) (algebraMap R (Thick I q r)) (fun a ha => by
    change Ideal.Quotient.mk _ (algebraMap R (CNode I q) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, K_pow]
    exact Ideal.mem_map_of_mem _ ha)

@[simp] theorem coefLift_mk (r : ℕ) (a : R) :
    coefLift I q r (Ideal.Quotient.mk _ a) = algebraMap R _ a := rfl

/-- `(R ⧸ I^r)[X,Y] → C ⧸ K^r`, `X ↦ [X]`, `Y ↦ [Y]`. -/
noncomputable def backPoly (r : ℕ) : MvPolynomial (Fin 2) (R ⧸ I ^ r) →+* Thick I q r :=
  eval₂Hom (coefLift I q r) (fun i => iotaS I q r (X i))

theorem iotaS_nodePoly (r : ℕ) : iotaS I q r (nodePoly q) = 0 := by
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (fHat I q)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

theorem backPoly_nodePoly (r : ℕ) : backPoly I q r (nodePoly (Ideal.Quotient.mk _ q)) = 0 := by
  rw [← iotaS_nodePoly I q r]
  rw [backPoly, coe_eval₂Hom, nodePoly, nodePoly, eval₂_sub, eval₂_mul, eval₂_X, eval₂_X,
    eval₂_C, coefLift_mk, algebraMap_thick, RingHom.map_sub, RingHom.map_mul]

/-- **The backward comparison map** `(R ⧸ I^r)[X,Y] ⧸ (XY - q̄) → C ⧸ K^r`. -/
noncomputable def backward (r : ℕ) : PolyThick I q r →+* Thick I q r :=
  Ideal.Quotient.lift _ (backPoly I q r) (lift_span_singleton _ (backPoly_nodePoly I q r))

theorem backward_comp_polyMk (r : ℕ) : (backward I q r).comp (polyMk I q r) = iotaS I q r := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change backPoly I q r (MvPolynomial.map (Ideal.Quotient.mk (I ^ r)) (C a)) = _
    rw [map_C]
    simp only [backPoly, coe_eval₂Hom, eval₂_C, coefLift_mk, algebraMap_thick]
  · intro i
    change backPoly I q r (MvPolynomial.map (Ideal.Quotient.mk (I ^ r)) (X i)) = _
    rw [map_X]
    simp only [backPoly, coe_eval₂Hom, eval₂_X]

theorem forward_comp_backward (r : ℕ) : (forward I q r).comp (backward I q r) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    change forward I q r (backPoly I q r (C (Ideal.Quotient.mk _ a))) = _
    simp only [backPoly, coe_eval₂Hom, eval₂_C, coefLift_mk, algebraMap_thick, forward_iotaS]
    simp [polyMk]
  · intro i
    change forward I q r (backPoly I q r (X i)) = _
    simp only [backPoly, coe_eval₂Hom, eval₂_X, forward_iotaS]
    simp [polyMk]

variable [IsNoetherianRing R]

theorem backward_comp_forward (r : ℕ) : (backward I q r).comp (forward I q r) = RingHom.id _ := by
  apply thick_ringHom_ext
  rw [RingHom.comp_assoc, forward_comp_iotaS, backward_comp_polyMk, RingHom.id_comp]

/-- **Finite-thickening comparison.** The canonical `R`-algebra isomorphism
`C ⧸ K^r ≃ₐ[R] (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)`. -/
noncomputable def thickEquiv (r : ℕ) : Thick I q r ≃ₐ[R] PolyThick I q r :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (forward I q r) (backward I q r)
    (forward_comp_backward I q r) (backward_comp_forward I q r))
    (fun a => by
      change forward I q r (iotaS I q r (C a)) = _
      rw [forward_iotaS]
      rw [polyMk, RingHom.comp_apply, map_C, ← Ideal.Quotient.mk_algebraMap,
        MvPolynomial.algebraMap_apply]
      rfl)

theorem thickEquiv_apply (r : ℕ) (z : Thick I q r) : thickEquiv I q r z = forward I q r z := rfl

/-- Formula on classes of elements of the completion (completion reduction). -/
theorem thickEquiv_mk (r : ℕ) (x : SHat I) :
    thickEquiv I q r (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (polyReduce I r (AdicCompletion.evalₐ (J I) r x)) := rfl

/-- Formula on polynomials. -/
theorem thickEquiv_iotaS (r : ℕ) (s : MvPolynomial (Fin 2) R) :
    thickEquiv I q r (iotaS I q r s) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk (I ^ r)) s) :=
  forward_iotaS I q r s

/-- Formula on `R`. -/
theorem thickEquiv_algebraMap (r : ℕ) (a : R) :
    thickEquiv I q r (algebraMap R _ a) = Ideal.Quotient.mk _ (C (Ideal.Quotient.mk _ a)) := by
  rw [algebraMap_thick, thickEquiv_iotaS, map_C]

/-- Formula on `X`. -/
theorem thickEquiv_X (r : ℕ) :
    thickEquiv I q r (iotaS I q r (X 0)) = Ideal.Quotient.mk _ (X 0) := by
  rw [thickEquiv_iotaS, map_X]

/-- Formula on `Y`. -/
theorem thickEquiv_Y (r : ℕ) :
    thickEquiv I q r (iotaS I q r (X 1)) = Ideal.Quotient.mk _ (X 1) := by
  rw [thickEquiv_iotaS, map_X]

theorem thickEquiv_symm_apply (r : ℕ) (z : PolyThick I q r) :
    (thickEquiv I q r).symm z = backward I q r z := rfl

/-- Inverse formula on coefficients. -/
theorem thickEquiv_symm_C (r : ℕ) (a : R) :
    (thickEquiv I q r).symm (Ideal.Quotient.mk _ (C (Ideal.Quotient.mk _ a))) =
      algebraMap R _ a := by
  change backPoly I q r _ = _
  simp only [backPoly, coe_eval₂Hom, eval₂_C, coefLift_mk]

/-- Inverse formula on variables. -/
theorem thickEquiv_symm_X (r : ℕ) (i : Fin 2) :
    (thickEquiv I q r).symm (Ideal.Quotient.mk _ (X i)) = iotaS I q r (X i) := by
  change backPoly I q r _ = _
  simp only [backPoly, coe_eval₂Hom, eval₂_X]

/-- **Uniqueness.** An `R`-algebra map `C ⧸ K^r → (R ⧸ I^r)[X,Y] ⧸ (XY - q̄)` sending the classes
of `X` and `Y` to `X` and `Y` is the comparison isomorphism. -/
theorem thickEquiv_unique (r : ℕ) (F : Thick I q r →ₐ[R] PolyThick I q r)
    (hX : F (iotaS I q r (X 0)) = Ideal.Quotient.mk _ (X 0))
    (hY : F (iotaS I q r (X 1)) = Ideal.Quotient.mk _ (X 1)) :
    F = (thickEquiv I q r).toAlgHom := by
  apply AlgHom.coe_ringHom_injective
  apply thick_ringHom_ext'
  · intro a
    change F (algebraMap R _ a) = thickEquiv I q r (algebraMap R _ a)
    rw [F.commutes, AlgEquiv.commutes]
  · change _ = thickEquiv I q r _; rw [thickEquiv_X]; exact hX
  · change _ = thickEquiv I q r _; rw [thickEquiv_Y]; exact hY

end Comparison

/-! ## Compatibility with the reduction maps -/

section Reduction

variable {R : Type*} [CommRing R] (I : Ideal R) (q : R)

/-- Reduction `C ⧸ K^r → C ⧸ K^s` for `s ≤ r`. -/
noncomputable def thickTrans {r s : ℕ} (h : s ≤ r) : Thick I q r →+* Thick I q s :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem thickTrans_iotaS {r s : ℕ} (h : s ≤ r) (x : MvPolynomial (Fin 2) R) :
    thickTrans I q h (iotaS I q r x) = iotaS I q s x := rfl

theorem map_factorPow_nodePoly {r s : ℕ} (h : s ≤ r) :
    MvPolynomial.map (Ideal.Quotient.factorPow I h) (nodePoly (Ideal.Quotient.mk (I ^ r) q)) =
      nodePoly (Ideal.Quotient.mk (I ^ s) q) := by
  simp [nodePoly]

/-- Reduction `(R ⧸ I^r)[X,Y] ⧸ (XY - q̄) → (R ⧸ I^s)[X,Y] ⧸ (XY - q̄)` for `s ≤ r`. -/
noncomputable def polyTrans {r s : ℕ} (h : s ≤ r) : PolyThick I q r →+* PolyThick I q s :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Ideal.Quotient.factorPow I h)))
    (lift_span_singleton _ (by
      rw [RingHom.comp_apply, map_factorPow_nodePoly, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _))

theorem polyTrans_comp_polyMk {r s : ℕ} (h : s ≤ r) :
    (polyTrans I q h).comp (polyMk I q r) = polyMk I q s := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change Ideal.Quotient.mk _ (MvPolynomial.map _ (MvPolynomial.map _ (C a))) =
      Ideal.Quotient.mk _ (MvPolynomial.map _ (C a))
    simp
  · intro i
    change Ideal.Quotient.mk _ (MvPolynomial.map _ (MvPolynomial.map _ (X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.map _ (X i))
    simp

variable [IsNoetherianRing R]

/-- **Compatibility with reductions**, as ring maps. -/
theorem forward_comp_thickTrans {r s : ℕ} (h : s ≤ r) :
    (forward I q s).comp (thickTrans I q h) = (polyTrans I q h).comp (forward I q r) := by
  apply thick_ringHom_ext
  rw [RingHom.comp_assoc, RingHom.comp_assoc, forward_comp_iotaS, polyTrans_comp_polyMk]
  exact RingHom.ext fun x => forward_iotaS I q s x

/-- **Compatibility with reductions** for all `r ≥ s`. -/
theorem thickEquiv_thickTrans {r s : ℕ} (h : s ≤ r) (z : Thick I q r) :
    thickEquiv I q s (thickTrans I q h z) = polyTrans I q h (thickEquiv I q r z) :=
  congrArg (fun F : Thick I q r →+* PolyThick I q s => F z) (forward_comp_thickTrans I q h)

end Reduction

/-! ## Naturality for coefficient/power maps -/

section Naturality

open GateAKernels.Task2 (completionMap completionMap_of evalₐ_completionMap levelMap levelMap_mk)

variable {R R' : Type*} [CommRing R] [CommRing R'] (I : Ideal R) (I' : Ideal R') (q : R)
variable (φ : R →+* R') (hφ : I.map φ ≤ I') (k : ℕ)

/-- The polynomial map `R[X,Y] → R'[X',Y']`, coefficients by `φ`, `X ↦ X'^k`, `Y ↦ Y'^k`. -/
noncomputable def powMap : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R' :=
  eval₂Hom (C.comp φ) (fun i => X i ^ k)

theorem powMap_C (a : R) : powMap φ k (C a) = C (φ a) := by simp [powMap]

theorem powMap_X (i : Fin 2) : powMap φ k (X i) = X i ^ k := by simp [powMap]

include hφ in
theorem powMap_J : (J I).map (powMap φ k) ≤ J I' := by
  have h : (powMap φ k).comp C = C.comp φ := RingHom.ext (powMap_C φ k)
  rw [J, J, Ideal.map_map, h, ← Ideal.map_map]
  exact Ideal.map_mono hφ

/-- The defining relation descends: `XY - q ↦ (X'Y')^k - q'^k`, divisible by `X'Y' - q'`. -/
theorem powMap_nodePoly (q' : R') (hq : φ q = q' ^ k) :
    nodePoly q' ∣ powMap φ k (nodePoly q) := by
  have : powMap φ k (nodePoly q) = (X 0 * X 1) ^ k - (C q') ^ k := by
    simp [nodePoly, powMap, hq, mul_pow]
  rw [this, nodePoly]
  exact sub_dvd_pow_sub_pow _ _ k

/-- The continuous extension `Ŝ → Ŝ'` of the polynomial map. -/
noncomputable def hatMap : SHat I →+* SHat I' :=
  completionMap (J I) (J I') (powMap φ k) (powMap_J I I' φ hφ k)

theorem hatMap_algebraMap (s : MvPolynomial (Fin 2) R) :
    hatMap I I' φ hφ k (algebraMap _ _ s) = algebraMap _ _ (powMap φ k s) :=
  completionMap_of _ _ _ _ s

/-- Continuity: at every level `n` the extension is the reduction of the polynomial map. -/
theorem evalₐ_hatMap (n : ℕ) (x : SHat I) :
    AdicCompletion.evalₐ (J I') n (hatMap I I' φ hφ k x) =
      levelMap (J I) (J I') (powMap φ k) (powMap_J I I' φ hφ k) n
        (AdicCompletion.evalₐ (J I) n x) :=
  evalₐ_completionMap _ _ _ _ n x

/-- Uniqueness of the continuous extension: a ring map `Ŝ → Ŝ'` whose positive levels are
induced by ring maps agreeing with the polynomial map on `R[X,Y]` is `hatMap`. -/
theorem hatMap_unique (Φ : SHat I →+* SHat I')
    (lam : ∀ n : ℕ, MvPolynomial (Fin 2) R ⧸ J I ^ (n + 1) →+*
      MvPolynomial (Fin 2) R' ⧸ J I' ^ (n + 1))
    (hlam : ∀ n s, lam n (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (powMap φ k s))
    (hΦ : ∀ n x, AdicCompletion.evalₐ (J I') (n + 1) (Φ x) =
      lam n (AdicCompletion.evalₐ (J I) (n + 1) x)) :
    Φ = hatMap I I' φ hφ k :=
  GateAKernels.Task2.eq_completionMap_of_levels _ _ _ _ Φ lam hlam hΦ

variable (q' : R') (hq : φ q = q' ^ k)

/-- The induced map `C → C'`. -/
noncomputable def cMap : CNode I q →+* CNode I' q' :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (hatMap I I' φ hφ k))
    (lift_span_singleton _ (by
      obtain ⟨c, hc⟩ := powMap_nodePoly q φ k q' hq
      have hf : fHat I q = algebraMap _ (SHat I) (nodePoly q) := rfl
      rw [RingHom.comp_apply, hf, hatMap_algebraMap, hc, RingHom.map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

theorem cMap_algebraMap (a : R) :
    cMap I I' q φ hφ k q' hq (algebraMap R _ a) = algebraMap R' _ (φ a) := by
  have ha : algebraMap R (SHat I) a =
      algebraMap (MvPolynomial (Fin 2) R) (SHat I) (C a) := rfl
  have ha' : algebraMap R' (SHat I') (φ a) =
      algebraMap (MvPolynomial (Fin 2) R') (SHat I') (C (φ a)) := rfl
  rw [← Ideal.Quotient.mk_algebraMap, cMap, Ideal.Quotient.lift_mk, RingHom.comp_apply, ha,
    hatMap_algebraMap, powMap_C, ← Ideal.Quotient.mk_algebraMap, ha']

include hφ in
theorem map_pow_le (r : ℕ) : (I ^ r).map φ ≤ I' ^ r := by
  rw [Ideal.map_pow]; exact Ideal.pow_right_mono hφ r

/-- The induced map `C ⧸ K^r → C' ⧸ K'^r`. -/
noncomputable def thickMap (r : ℕ) : Thick I q r →+* Thick I' q' r :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (cMap I I' q φ hφ k q' hq)) (by
    have : K I q ^ r ≤ RingHom.ker ((Ideal.Quotient.mk (K I' q' ^ r)).comp
        (cMap I I' q φ hφ k q' hq)) := by
      rw [K_pow, Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
      rw [cMap_algebraMap, Ideal.Quotient.eq_zero_iff_mem, K_pow]
      exact Ideal.mem_map_of_mem _ (map_pow_le I I' φ hφ r (Ideal.mem_map_of_mem φ ha))
    exact fun a ha => this ha)

theorem thickMap_iotaS (r : ℕ) (s : MvPolynomial (Fin 2) R) :
    thickMap I I' q φ hφ k q' hq r (iotaS I q r s) = iotaS I' q' r (powMap φ k s) := by
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (hatMap I I' φ hφ k (algebraMap _ _ s))) = _
  rw [hatMap_algebraMap]
  rfl

/-- The polynomial map at level `r` on coefficients: `R[X,Y]`-level map
`(R ⧸ I^r)[X,Y] → (R' ⧸ I'^r)[X',Y']`, `X ↦ X'^k`, `Y ↦ Y'^k`. -/
noncomputable def polyPowMapAux (r : ℕ) :
    MvPolynomial (Fin 2) (R ⧸ I ^ r) →+* MvPolynomial (Fin 2) (R' ⧸ I' ^ r) :=
  eval₂Hom (C.comp (Ideal.quotientMap (I' ^ r) φ (Ideal.map_le_iff_le_comap.mp
    (map_pow_le I I' φ hφ r)))) (fun i => X i ^ k)

/-- The polynomial quotient map
`(R ⧸ I^r)[X,Y] ⧸ (XY - q̄) → (R' ⧸ I'^r)[X',Y'] ⧸ (X'Y' - q̄')`. -/
noncomputable def polyPowMap (r : ℕ) : PolyThick I q r →+* PolyThick I' q' r :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (polyPowMapAux I I' φ hφ k r))
    (lift_span_singleton _ (by
      have : polyPowMapAux I I' φ hφ k r (nodePoly (Ideal.Quotient.mk _ q)) =
          MvPolynomial.map (Ideal.Quotient.mk (I' ^ r)) (powMap φ k (nodePoly q)) := by
        simp [polyPowMapAux, powMap, nodePoly]
      obtain ⟨c, hc⟩ := powMap_nodePoly q φ k q' hq
      rw [RingHom.comp_apply, this, hc, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mul_mem_right _ _ ?_
      convert Ideal.mem_span_singleton_self _ using 1
      simp [nodePoly]))

theorem polyPowMap_C (r : ℕ) (a : R) :
    polyPowMap I I' q φ hφ k q' hq r (Ideal.Quotient.mk _ (C (Ideal.Quotient.mk _ a))) =
      Ideal.Quotient.mk _ (C (Ideal.Quotient.mk _ (φ a))) := by
  change Ideal.Quotient.mk _ (polyPowMapAux I I' φ hφ k r _) = _
  simp [polyPowMapAux]

theorem polyPowMap_X (r : ℕ) (i : Fin 2) :
    polyPowMap I I' q φ hφ k q' hq r (Ideal.Quotient.mk _ (X i)) =
      Ideal.Quotient.mk _ (X i ^ k) := by
  change Ideal.Quotient.mk _ (polyPowMapAux I I' φ hφ k r _) = _
  simp [polyPowMapAux]

theorem polyPowMap_comp_polyMk (r : ℕ) :
    (polyPowMap I I' q φ hφ k q' hq r).comp (polyMk I q r) =
      (polyMk I' q' r).comp (powMap φ k) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, powMap_C]
    change polyPowMap I I' q φ hφ k q' hq r
      (Ideal.Quotient.mk _ (MvPolynomial.map _ (C a))) = Ideal.Quotient.mk _ (MvPolynomial.map _ _)
    rw [map_C, map_C, polyPowMap_C]
  · intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, powMap_X]
    change polyPowMap I I' q φ hφ k q' hq r
      (Ideal.Quotient.mk _ (MvPolynomial.map _ (X i))) = Ideal.Quotient.mk _ (MvPolynomial.map _ _)
    rw [map_X, polyPowMap_X]
    simp

variable [IsNoetherianRing R]

/-- **Naturality** of the finite-thickening comparison, as ring maps. -/
theorem forward_comp_thickMap (r : ℕ) :
    (forward I' q' r).comp (thickMap I I' q φ hφ k q' hq r) =
      (polyPowMap I I' q φ hφ k q' hq r).comp (forward I q r) := by
  apply thick_ringHom_ext
  rw [RingHom.comp_assoc, RingHom.comp_assoc, forward_comp_iotaS, polyPowMap_comp_polyMk]
  exact RingHom.ext fun s => by
    simp only [RingHom.comp_apply]
    rw [thickMap_iotaS, forward_iotaS]

/-- **Naturality**: the finite-thickening isomorphisms intertwine the map `C ⧸ K^r → C' ⧸ K'^r`
induced by `φ`, `X ↦ X'^k`, `Y ↦ Y'^k` with the polynomial quotient map, at every `r`. -/
theorem thickEquiv_naturality [IsNoetherianRing R'] (r : ℕ) (z : Thick I q r) :
    thickEquiv I' q' r (thickMap I I' q φ hφ k q' hq r z) =
      polyPowMap I I' q φ hφ k q' hq r (thickEquiv I q r z) :=
  congrArg (fun F : Thick I q r →+* PolyThick I' q' r => F z)
    (forward_comp_thickMap I I' q φ hφ k q' hq r)

end Naturality

/-! ## The special fibre `r = 1` -/

section SpecialFibre

variable {R : Type*} [CommRing R] (I : Ideal R) (q : R)

theorem span_nodePoly_one (hq : q ∈ I) :
    Ideal.span {nodePoly (Ideal.Quotient.mk (I ^ 1) q)} =
      Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) (R ⧸ I ^ 1))} := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [pow_one]), nodePoly, map_zero, sub_zero]

variable [IsNoetherianRing R]

/-- **Special fibre.** For `q ∈ I`, `C ⧸ K ≃ₐ[R] (R ⧸ I)[X,Y] ⧸ (XY)`, sending `[X] ↦ X`,
`[Y] ↦ Y`. -/
noncomputable def specialFibreEquiv (hq : q ∈ I) :
    Thick I q 1 ≃ₐ[R]
      MvPolynomial (Fin 2) (R ⧸ I) ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) (R ⧸ I))} :=
  ((thickEquiv I q 1).trans (Ideal.quotientEquivAlgOfEq R (span_nodePoly_one I q hq))).trans
    (Ideal.quotientEquivAlg _ _
      (MvPolynomial.mapAlgEquiv (Fin 2) (Ideal.quotientEquivAlgOfEq R (pow_one I)))
      (by rw [Ideal.map_span, Set.image_singleton]; simp))

theorem specialFibreEquiv_X (hq : q ∈ I) (i : Fin 2) :
    specialFibreEquiv I q hq (iotaS I q 1 (X i)) = Ideal.Quotient.mk _ (X i) := by
  simp [specialFibreEquiv, thickEquiv_iotaS, Ideal.quotientEquivAlg, Ideal.quotientEquiv]

end SpecialFibre

end GateAKernels.FiniteThickening

#print axioms GateAKernels.FiniteThickening.ker_evalₐ_eq
#print axioms GateAKernels.FiniteThickening.K_pow_eq_map
#print axioms GateAKernels.FiniteThickening.iotaS_surjective
#print axioms GateAKernels.FiniteThickening.thickEquiv
#print axioms GateAKernels.FiniteThickening.thickEquiv_mk
#print axioms GateAKernels.FiniteThickening.thickEquiv_algebraMap
#print axioms GateAKernels.FiniteThickening.thickEquiv_X
#print axioms GateAKernels.FiniteThickening.thickEquiv_Y
#print axioms GateAKernels.FiniteThickening.thickEquiv_unique
#print axioms GateAKernels.FiniteThickening.thickEquiv_thickTrans
#print axioms GateAKernels.FiniteThickening.powMap_nodePoly
#print axioms GateAKernels.FiniteThickening.hatMap
#print axioms GateAKernels.FiniteThickening.evalₐ_hatMap
#print axioms GateAKernels.FiniteThickening.hatMap_unique
#print axioms GateAKernels.FiniteThickening.cMap
#print axioms GateAKernels.FiniteThickening.thickMap
#print axioms GateAKernels.FiniteThickening.polyPowMap
#print axioms GateAKernels.FiniteThickening.thickEquiv_naturality
#print axioms GateAKernels.FiniteThickening.specialFibreEquiv
#print axioms GateAKernels.FiniteThickening.specialFibreEquiv_X
