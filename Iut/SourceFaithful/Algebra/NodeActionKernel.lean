module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Task K1: semilinear maps of node rings and their adic completions
-/

@[expose] public section

noncomputable section

namespace GateAKernels.Task1

open MvPolynomial

variable {R : Type*} [CommRing R]

/-! ## Milestone 1: the polynomial node algebra -/

/-- The node relation `X * Y - q` in `R[X, Y] = MvPolynomial (Fin 2) R`. -/
def nodeRel (q : R) : MvPolynomial (Fin 2) R := X 0 * X 1 - C q

/-- The polynomial node algebra `B_q = R[X,Y] / (XY - q)`. -/
abbrev NodeRing (q : R) : Type _ := MvPolynomial (Fin 2) R ⧸ Ideal.span {nodeRel q}

/-- The coefficient map `c : R →+* B_q`. -/
def coeff (q : R) : R →+* NodeRing q := (Ideal.Quotient.mk _).comp C

/-- The generator `x` (class of `X 0`). -/
def nx (q : R) : NodeRing q := Ideal.Quotient.mk _ (X 0)

/-- The generator `y` (class of `X 1`). -/
def ny (q : R) : NodeRing q := Ideal.Quotient.mk _ (X 1)

/-- The defining relation `x * y = c q` in `B_q`. -/
theorem nx_mul_ny (q : R) : nx q * ny q = coeff q q := by
  simp only [nx, ny, coeff, RingHom.comp_apply, ← map_mul]
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- Extensionality for ring maps out of `B_q`: agreement on all coefficients, `x`, `y`. -/
theorem ringHom_ext {q : R} {S : Type*} [Semiring S] {f g : NodeRing q →+* S}
    (hc : ∀ r, f (coeff q r) = g (coeff q r)) (hx : f (nx q) = g (nx q))
    (hy : f (ny q) = g (ny q)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · intro i
    fin_cases i
    · exact hx
    · exact hy

/-- Universal property of `B_q`: a ring map `g : R →+* S` and elements `u v : S` with
`u * v = g q` induce a ring map `B_q →+* S`. -/
def lift {q : R} {S : Type*} [CommRing S] (g : R →+* S) (u v : S) (h : u * v = g q) :
    NodeRing q →+* S :=
  Ideal.Quotient.lift (Ideal.span {nodeRel q}) (eval₂Hom g ![u, v]) (by
    intro p hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [nodeRel, h])

@[simp] theorem lift_coeff {q : R} {S : Type*} [CommRing S] (g : R →+* S) (u v : S)
    (h : u * v = g q) (r : R) : lift g u v h (coeff q r) = g r := by
  simp [lift, coeff]

@[simp] theorem lift_nx {q : R} {S : Type*} [CommRing S] (g : R →+* S) (u v : S)
    (h : u * v = g q) : lift g u v h (nx q) = u := by
  simp [lift, nx]

@[simp] theorem lift_ny {q : R} {S : Type*} [CommRing S] (g : R →+* S) (u v : S)
    (h : u * v = g q) : lift g u v h (ny q) = v := by
  simp [lift, ny]

/-- The semilinear node endomorphism `F(φ, a, b)`:
`c r ↦ c (φ r)`, `x ↦ c a * x`, `y ↦ c b * y`, defined when `a * b * q = φ q`. -/
def nodeMap (q : R) (φ : R →+* R) (a b : R) (h : a * b * q = φ q) :
    NodeRing q →+* NodeRing q :=
  lift ((coeff q).comp φ) (coeff q a * nx q) (coeff q b * ny q) (by
    calc coeff q a * nx q * (coeff q b * ny q) = coeff q (a * b) * (nx q * ny q) := by
          rw [map_mul]; ring
      _ = coeff q (a * b * q) := by rw [nx_mul_ny, ← map_mul]
      _ = ((coeff q).comp φ) q := by rw [h]; rfl)

variable {q : R}

@[simp] theorem nodeMap_coeff (φ : R →+* R) (a b : R) (h : a * b * q = φ q) (r : R) :
    nodeMap q φ a b h (coeff q r) = coeff q (φ r) := by
  simp [nodeMap]

@[simp] theorem nodeMap_nx (φ : R →+* R) (a b : R) (h : a * b * q = φ q) :
    nodeMap q φ a b h (nx q) = coeff q a * nx q := by
  simp [nodeMap]

@[simp] theorem nodeMap_ny (φ : R →+* R) (a b : R) (h : a * b * q = φ q) :
    nodeMap q φ a b h (ny q) = coeff q b * ny q := by
  simp [nodeMap]

/-- The relation for the composite factors, derived from the two given relations. -/
theorem comp_rel {φ ψ : R →+* R} {a b d e : R} (h₁ : a * b * q = φ q)
    (h₂ : d * e * q = ψ q) : φ d * a * (φ e * b) * q = (φ.comp ψ) q := by
  calc φ d * a * (φ e * b) * q = φ (d * e) * (a * b * q) := by rw [map_mul]; ring
    _ = φ (d * e) * φ q := by rw [h₁]
    _ = φ (d * e * q) := by rw [map_mul φ (d * e)]
    _ = (φ.comp ψ) q := by rw [h₂]; rfl

/-- Composition: `F(φ,a,b) ∘ F(ψ,d,e) = F(φ ∘ ψ, φ d * a, φ e * b)`.
(`F(φ,a,b)` is applied *after* `F(ψ,d,e)`.) -/
theorem nodeMap_comp {φ ψ : R →+* R} {a b d e : R} (h₁ : a * b * q = φ q)
    (h₂ : d * e * q = ψ q) :
    (nodeMap q φ a b h₁).comp (nodeMap q ψ d e h₂) =
      nodeMap q (φ.comp ψ) (φ d * a) (φ e * b) (comp_rel h₁ h₂) := by
  apply ringHom_ext
  · intro r; simp
  · simp; ring
  · simp; ring

theorem id_rel : (1 : R) * 1 * q = (RingHom.id R) q := by simp

/-- Identity: `F(id, 1, 1) = id`. -/
theorem nodeMap_id : nodeMap q (RingHom.id R) 1 1 id_rel = RingHom.id (NodeRing q) := by
  apply ringHom_ext <;> simp

/-- Congruence: `nodeMap` only depends on the data `φ, a, b` (the proof is irrelevant). -/
theorem nodeMap_congr {φ φ' : R →+* R} {a a' b b' : R} (h : a * b * q = φ q)
    (h' : a' * b' * q = φ' q) (hφ : φ = φ') (ha : a = a') (hb : b = b') :
    nodeMap q φ a b h = nodeMap q φ' a' b' h' := by
  subst hφ ha hb; rfl

/-- The relation for the inverse factors `φ⁻¹(a⁻¹), φ⁻¹(b⁻¹)`. -/
theorem inv_rel (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q) :
    φ.symm ((a⁻¹ : Rˣ) : R) * φ.symm ((b⁻¹ : Rˣ) : R) * q =
      (φ.symm : R →+* R) q := by
  apply φ.injective
  simp only [map_mul, RingEquiv.apply_symm_apply, RingEquiv.coe_toRingHom]
  calc ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * φ q
      = ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * (a * b * q) := by rw [h]
    _ = (((a⁻¹ * a : Rˣ)) : R) * (((b⁻¹ * b : Rˣ)) : R) * q := by push_cast; ring
    _ = q := by simp

theorem coeff_inv_mul_cancel (u : Rˣ) (z : NodeRing q) :
    coeff q ((u⁻¹ : Rˣ) : R) * (coeff q (u : R) * z) = z := by
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- Inverse, first equation: `F(φ,a,b) ∘ F(φ⁻¹, φ⁻¹(a⁻¹), φ⁻¹(b⁻¹)) = id`. -/
theorem nodeMap_comp_inv (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q) :
    (nodeMap q (φ : R →+* R) a b h).comp
        (nodeMap q (φ.symm : R →+* R) (φ.symm ((a⁻¹ : Rˣ) : R)) (φ.symm ((b⁻¹ : Rˣ) : R))
          (inv_rel φ a b h)) = RingHom.id (NodeRing q) := by
  apply ringHom_ext
  · intro r; simp
  · rw [RingHom.comp_apply, nodeMap_nx, map_mul, nodeMap_coeff, nodeMap_nx]
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, RingHom.id_apply]
    exact coeff_inv_mul_cancel a _
  · rw [RingHom.comp_apply, nodeMap_ny, map_mul, nodeMap_coeff, nodeMap_ny]
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, RingHom.id_apply]
    exact coeff_inv_mul_cancel b _

/-- Inverse, second equation: `F(φ⁻¹, φ⁻¹(a⁻¹), φ⁻¹(b⁻¹)) ∘ F(φ,a,b) = id`. -/
theorem nodeMap_inv_comp (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q) :
    (nodeMap q (φ.symm : R →+* R) (φ.symm ((a⁻¹ : Rˣ) : R)) (φ.symm ((b⁻¹ : Rˣ) : R))
          (inv_rel φ a b h)).comp (nodeMap q (φ : R →+* R) a b h) =
      RingHom.id (NodeRing q) := by
  apply ringHom_ext
  · intro r; simp
  · rw [RingHom.comp_apply, nodeMap_nx, map_mul, nodeMap_coeff, nodeMap_nx, ← mul_assoc,
      ← map_mul]
    simp only [RingEquiv.coe_toRingHom, RingHom.id_apply, ← map_mul φ.symm, Units.mul_inv,
      map_one, one_mul]
  · rw [RingHom.comp_apply, nodeMap_ny, map_mul, nodeMap_coeff, nodeMap_ny, ← mul_assoc,
      ← map_mul]
    simp only [RingEquiv.coe_toRingHom, RingHom.id_apply, ← map_mul φ.symm, Units.mul_inv,
      map_one, one_mul]

/-! ## Milestone 2: adic completions -/

section AdicGeneral

open AdicCompletion

variable {S : Type*} [CommRing S] (J : Ideal S)

/-- Compatibility of the level-`n` evaluations of the adic completion. -/
theorem factorPow_evalₐ {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion J S) :
    Ideal.Quotient.factorPow J hmn (evalₐ J n x) = evalₐ J m x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective J S x
  rw [evalₐ_mk, evalₐ_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h := f.property hmn
  rw [SModEq.sub_mem] at h
  have h' : (J ^ m • ⊤ : Submodule S S) = J ^ m := by ext; simp
  rw [h'] at h
  rw [← neg_sub]
  exact (J ^ m).neg_mem h

theorem evalₐ_eq_zero_of_le {m n : ℕ} (hmn : m ≤ n) {x : AdicCompletion J S}
    (h : evalₐ J n x = 0) : evalₐ J m x = 0 := by
  rw [← factorPow_evalₐ J hmn, h, map_zero]

/-- Density of `S` in its completion, at every finite level. -/
theorem exists_evalₐ_sub_algebraMap_eq_zero (n : ℕ) (x : AdicCompletion J S) :
    ∃ s : S, evalₐ J n (x - algebraMap S (AdicCompletion J S) s) = 0 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
  refine ⟨s, ?_⟩
  rw [map_sub, AlgHom.commutes, ← hs, Ideal.Quotient.algebraMap_eq, sub_self]

/-- Adic continuity ("ideal control") of a map between adic completions: for every target level
`n` there is a source level `m` such that elements vanishing at level `m` are sent to elements
vanishing at level `n`. -/
def AdicContinuous {S' : Type*} [CommRing S'] (J' : Ideal S')
    (g : AdicCompletion J S →+* AdicCompletion J' S') : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ x, evalₐ J m x = 0 → evalₐ J' n (g x) = 0

theorem AdicContinuous.id : AdicContinuous J J (RingHom.id (AdicCompletion J S)) :=
  fun n => ⟨n, fun _ h => h⟩

theorem AdicContinuous.comp {S' S'' : Type*} [CommRing S'] [CommRing S''] {J : Ideal S}
    {J' : Ideal S'} {J'' : Ideal S''} {g : AdicCompletion J' S' →+* AdicCompletion J'' S''}
    {f : AdicCompletion J S →+* AdicCompletion J' S'} (hg : AdicContinuous J' J'' g)
    (hf : AdicContinuous J J' f) : AdicContinuous J J'' (g.comp f) := by
  intro n
  obtain ⟨m, hm⟩ := hg n
  obtain ⟨k, hk⟩ := hf m
  exact ⟨k, fun x hx => hm _ (hk x hx)⟩

/-- **Adic extensionality, completion target.** Two adically continuous ring maps from the
`J`-adic completion of `S` to an adic completion agree as soon as they agree on (the image of)
`S`. No Noetherian or finiteness hypotheses are needed. -/
theorem adic_ringHom_ext {S' : Type*} [CommRing S'] {J' : Ideal S'}
    {g₁ g₂ : AdicCompletion J S →+* AdicCompletion J' S'}
    (hc₁ : AdicContinuous J J' g₁) (hc₂ : AdicContinuous J J' g₂)
    (h : ∀ s, g₁ (algebraMap S _ s) = g₂ (algebraMap S _ s)) : g₁ = g₂ := by
  refine RingHom.ext fun x => ?_
  apply ext_evalₐ
  intro n
  obtain ⟨m₁, hm₁⟩ := hc₁ n
  obtain ⟨m₂, hm₂⟩ := hc₂ n
  obtain ⟨s, hs⟩ := exists_evalₐ_sub_algebraMap_eq_zero J (max m₁ m₂) x
  have e₁ := hm₁ _ (evalₐ_eq_zero_of_le J (le_max_left _ _) hs)
  have e₂ := hm₂ _ (evalₐ_eq_zero_of_le J (le_max_right _ _) hs)
  rw [map_sub, map_sub, sub_eq_zero] at e₁ e₂
  rw [e₁, e₂, h]

/-- **Adic extensionality, separated target.** Let `T` be a ring which is a module over `A`,
separated (`IsHausdorff`) for an ideal `K` of `A`. Two ring maps from the `J`-adic completion
of `S` to `T` which are continuous in the sense that elements vanishing at a sufficiently high
level are sent into `K ^ n • T`, and which agree on `S`, are equal. -/
theorem adic_ringHom_ext_of_isHausdorff {A T : Type*} [CommRing A] [CommRing T] [Module A T]
    (K : Ideal A) [hT : IsHausdorff K T] {g₁ g₂ : AdicCompletion J S →+* T}
    (hc₁ : ∀ n : ℕ, ∃ m : ℕ, ∀ x, evalₐ J m x = 0 → g₁ x ∈ (K ^ n • ⊤ : Submodule A T))
    (hc₂ : ∀ n : ℕ, ∃ m : ℕ, ∀ x, evalₐ J m x = 0 → g₂ x ∈ (K ^ n • ⊤ : Submodule A T))
    (h : ∀ s, g₁ (algebraMap S _ s) = g₂ (algebraMap S _ s)) : g₁ = g₂ := by
  ext x
  rw [← sub_eq_zero]
  apply hT.haus
  intro n
  rw [SModEq.zero]
  obtain ⟨m₁, hm₁⟩ := hc₁ n
  obtain ⟨m₂, hm₂⟩ := hc₂ n
  obtain ⟨s, hs⟩ := exists_evalₐ_sub_algebraMap_eq_zero J (max m₁ m₂) x
  have e₁ := hm₁ _ (evalₐ_eq_zero_of_le J (le_max_left _ _) hs)
  have e₂ := hm₂ _ (evalₐ_eq_zero_of_le J (le_max_right _ _) hs)
  have : g₁ x - g₂ x = g₁ (x - algebraMap S _ s) - g₂ (x - algebraMap S _ s) := by
    simp only [map_sub, h]; ring
  rw [this]
  exact Submodule.sub_mem _ e₁ e₂

theorem pow_le_comap_pow {f : S →+* S} (hf : J ≤ J.comap f) (n : ℕ) :
    J ^ n ≤ (J ^ n).comap f :=
  (Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow f n)

/-- The level-`n` maps `Ŝ → S/J^n → S/J^n` induced by `f`. -/
def complMapLevel (f : S →+* S) (hf : J ≤ J.comap f) (n : ℕ) :
    AdicCompletion J S →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f (pow_le_comap_pow J hf n)).comp
    (evalₐ J n : AdicCompletion J S →+* S ⧸ J ^ n)

theorem complMapLevel_compat (f : S →+* S) (hf : J ≤ J.comap f) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (complMapLevel J f hf n) = complMapLevel J f hf m := by
  ext x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
  have hm : evalₐ J m x = Ideal.Quotient.mk _ s := by
    rw [← factorPow_evalₐ J hle, ← hs, Ideal.Quotient.factor_mk]
  simp only [complMapLevel, RingHom.comp_apply, AlgHom.coe_toRingHom, ← hs, hm,
    Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

/-- The completion of a ring endomorphism `f` of `S` with `f(J) ⊆ J`, constructed by the
universal property of the adic completion (`AdicCompletion.liftRingHom`). -/
def complMap (f : S →+* S) (hf : J ≤ J.comap f) : AdicCompletion J S →+* AdicCompletion J S :=
  liftRingHom J (complMapLevel J f hf) (fun hle => complMapLevel_compat J f hf hle)

theorem evalₐ_complMap (f : S →+* S) (hf : J ≤ J.comap f) (n : ℕ) (x : AdicCompletion J S) :
    evalₐ J n (complMap J f hf x) =
      Ideal.quotientMap (J ^ n) f (pow_le_comap_pow J hf n) (evalₐ J n x) := by
  simp [complMap, complMapLevel]

@[simp] theorem complMap_algebraMap (f : S →+* S) (hf : J ≤ J.comap f) (s : S) :
    complMap J f hf (algebraMap S _ s) = algebraMap S _ (f s) := by
  apply ext_evalₐ
  intro n
  rw [evalₐ_complMap, AlgHom.commutes, AlgHom.commutes]
  simp [Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

theorem complMap_adicContinuous (f : S →+* S) (hf : J ≤ J.comap f) :
    AdicContinuous J J (complMap J f hf) := by
  intro n
  refine ⟨n, fun x hx => ?_⟩
  rw [evalₐ_complMap, hx, map_zero]

theorem complMap_comp (f g : S →+* S) (hf : J ≤ J.comap f) (hg : J ≤ J.comap g) :
    (complMap J f hf).comp (complMap J g hg) =
      complMap J (f.comp g) (hg.trans (Ideal.comap_mono hf)) :=
  adic_ringHom_ext J ((complMap_adicContinuous J f hf).comp (complMap_adicContinuous J g hg))
    (complMap_adicContinuous J _ _) (fun s => by simp)

theorem complMap_id :
    complMap J (RingHom.id S) (fun _ hx => hx) = RingHom.id (AdicCompletion J S) :=
  adic_ringHom_ext J (complMap_adicContinuous J _ _) (AdicContinuous.id J) (fun s => by simp)

theorem complMap_congr {f f' : S →+* S} (hf : J ≤ J.comap f) (hf' : J ≤ J.comap f')
    (h : f = f') : complMap J f hf = complMap J f' hf' := by
  subst h; rfl

end AdicGeneral

section NodeCompletion

open AdicCompletion

variable (q) (I : Ideal R)

/-- The image ideal `J = I · B_q` of `I` in the node algebra. -/
def nodeIdeal : Ideal (NodeRing q) := I.map (coeff q)

/-- The `J`-adic completion of `B_q`. -/
abbrev CompletedNode : Type _ := AdicCompletion (nodeIdeal q I) (NodeRing q)

/-- The canonical map `B_q → B̂_q`. -/
abbrev toCompleted : NodeRing q →+* CompletedNode q I :=
  algebraMap (NodeRing q) (CompletedNode q I)

variable {q I}

theorem nodeMap_ideal_le {φ : R →+* R} {a b : R} (h : a * b * q = φ q) (hI : I ≤ I.comap φ) :
    nodeIdeal q I ≤ (nodeIdeal q I).comap (nodeMap q φ a b h) := by
  unfold nodeIdeal
  rw [Ideal.map_le_iff_le_comap]
  intro i hi
  simp only [Ideal.mem_comap, nodeMap_coeff]
  exact Ideal.mem_map_of_mem _ (hI hi)

/-- The completed node map `F̂(φ, a, b)` on `B̂_q`, for `φ(I) ⊆ I`. -/
def complNodeMap (φ : R →+* R) (a b : R) (h : a * b * q = φ q) (hI : I ≤ I.comap φ) :
    CompletedNode q I →+* CompletedNode q I :=
  complMap (nodeIdeal q I) (nodeMap q φ a b h) (nodeMap_ideal_le h hI)

@[simp] theorem complNodeMap_coeff (φ : R →+* R) (a b : R) (h : a * b * q = φ q)
    (hI : I ≤ I.comap φ) (r : R) :
    complNodeMap φ a b h hI (toCompleted q I (coeff q r)) = toCompleted q I (coeff q (φ r)) := by
  simp [complNodeMap]

@[simp] theorem complNodeMap_nx (φ : R →+* R) (a b : R) (h : a * b * q = φ q)
    (hI : I ≤ I.comap φ) :
    complNodeMap φ a b h hI (toCompleted q I (nx q)) =
      toCompleted q I (coeff q a) * toCompleted q I (nx q) := by
  simp [complNodeMap]

@[simp] theorem complNodeMap_ny (φ : R →+* R) (a b : R) (h : a * b * q = φ q)
    (hI : I ≤ I.comap φ) :
    complNodeMap φ a b h hI (toCompleted q I (ny q)) =
      toCompleted q I (coeff q b) * toCompleted q I (ny q) := by
  simp [complNodeMap]

theorem complNodeMap_adicContinuous (φ : R →+* R) (a b : R) (h : a * b * q = φ q)
    (hI : I ≤ I.comap φ) : AdicContinuous _ _ (complNodeMap φ a b h hI) :=
  complMap_adicContinuous _ _ _

/-- **Completed extensionality on generators.** Two adically continuous ring maps from `B̂_q`
to any adic completion agree once they agree on the images of all coefficients, `x` and `y`. -/
theorem completedNode_ringHom_ext {S' : Type*} [CommRing S'] {J' : Ideal S'}
    {g₁ g₂ : CompletedNode q I →+* AdicCompletion J' S'}
    (hc₁ : AdicContinuous _ J' g₁) (hc₂ : AdicContinuous _ J' g₂)
    (hc : ∀ r, g₁ (toCompleted q I (coeff q r)) = g₂ (toCompleted q I (coeff q r)))
    (hx : g₁ (toCompleted q I (nx q)) = g₂ (toCompleted q I (nx q)))
    (hy : g₁ (toCompleted q I (ny q)) = g₂ (toCompleted q I (ny q))) : g₁ = g₂ := by
  refine adic_ringHom_ext _ hc₁ hc₂ (fun s => ?_)
  have := ringHom_ext (f := g₁.comp (toCompleted q I)) (g := g₂.comp (toCompleted q I)) hc hx hy
  exact congrArg (fun g => g s) this

/-- **Completed extensionality on generators, separated target.** -/
theorem completedNode_ringHom_ext_of_isHausdorff {A T : Type*} [CommRing A] [CommRing T]
    [Module A T] (K : Ideal A) [IsHausdorff K T] {g₁ g₂ : CompletedNode q I →+* T}
    (hc₁ : ∀ n : ℕ, ∃ m : ℕ, ∀ x, evalₐ _ m x = 0 → g₁ x ∈ (K ^ n • ⊤ : Submodule A T))
    (hc₂ : ∀ n : ℕ, ∃ m : ℕ, ∀ x, evalₐ _ m x = 0 → g₂ x ∈ (K ^ n • ⊤ : Submodule A T))
    (hc : ∀ r, g₁ (toCompleted q I (coeff q r)) = g₂ (toCompleted q I (coeff q r)))
    (hx : g₁ (toCompleted q I (nx q)) = g₂ (toCompleted q I (nx q)))
    (hy : g₁ (toCompleted q I (ny q)) = g₂ (toCompleted q I (ny q))) : g₁ = g₂ := by
  refine adic_ringHom_ext_of_isHausdorff _ K hc₁ hc₂ (fun s => ?_)
  have := ringHom_ext (f := g₁.comp (toCompleted q I)) (g := g₂.comp (toCompleted q I)) hc hx hy
  exact congrArg (fun g => g s) this

/-- Completed composition (`F̂(φ,a,b)` applied after `F̂(ψ,d,e)`). -/
theorem complNodeMap_comp {φ ψ : R →+* R} {a b d e : R} (h₁ : a * b * q = φ q)
    (h₂ : d * e * q = ψ q) (hI₁ : I ≤ I.comap φ) (hI₂ : I ≤ I.comap ψ) :
    (complNodeMap φ a b h₁ hI₁).comp (complNodeMap ψ d e h₂ hI₂) =
      complNodeMap (φ.comp ψ) (φ d * a) (φ e * b) (comp_rel h₁ h₂)
        (hI₂.trans (Ideal.comap_mono hI₁)) :=
  completedNode_ringHom_ext
    ((complNodeMap_adicContinuous _ _ _ _ _).comp (complNodeMap_adicContinuous _ _ _ _ _))
    (complNodeMap_adicContinuous _ _ _ _ _) (fun r => by simp)
    (by simp only [RingHom.comp_apply, complNodeMap_nx, map_mul, complNodeMap_coeff]; ring)
    (by simp only [RingHom.comp_apply, complNodeMap_ny, map_mul, complNodeMap_coeff]; ring)

/-- Completed identity: `F̂(id, 1, 1) = id`. -/
theorem complNodeMap_id :
    complNodeMap (q := q) (I := I) (RingHom.id R) 1 1 id_rel (fun _ hx => hx) =
      RingHom.id (CompletedNode q I) :=
  completedNode_ringHom_ext (complNodeMap_adicContinuous _ _ _ _ _) (AdicContinuous.id _)
    (fun r => by simp) (by simp) (by simp)

theorem toCompleted_coeff_inv_mul_cancel (u : Rˣ) (z : CompletedNode q I) :
    toCompleted q I (coeff q ((u⁻¹ : Rˣ) : R)) * (toCompleted q I (coeff q (u : R)) * z) = z := by
  rw [← mul_assoc, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, one_mul]

/-- Completed inverse, first equation. Requires `φ(I) ⊆ I` and `φ⁻¹(I) ⊆ I`. -/
theorem complNodeMap_comp_inv (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q)
    (hI : I ≤ I.comap (φ : R →+* R)) (hI' : I ≤ I.comap (φ.symm : R →+* R)) :
    (complNodeMap (φ : R →+* R) a b h hI).comp
        (complNodeMap (φ.symm : R →+* R) (φ.symm ((a⁻¹ : Rˣ) : R)) (φ.symm ((b⁻¹ : Rˣ) : R))
          (inv_rel φ a b h) hI') = RingHom.id (CompletedNode q I) :=
  completedNode_ringHom_ext
    ((complNodeMap_adicContinuous _ _ _ _ _).comp (complNodeMap_adicContinuous _ _ _ _ _))
    (AdicContinuous.id _) (fun r => by simp)
    (by
      rw [RingHom.comp_apply, complNodeMap_nx, map_mul, complNodeMap_coeff, complNodeMap_nx]
      simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, RingHom.id_apply]
      exact toCompleted_coeff_inv_mul_cancel a _)
    (by
      rw [RingHom.comp_apply, complNodeMap_ny, map_mul, complNodeMap_coeff, complNodeMap_ny]
      simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, RingHom.id_apply]
      exact toCompleted_coeff_inv_mul_cancel b _)

/-- Completed inverse, second equation. -/
theorem complNodeMap_inv_comp (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q)
    (hI : I ≤ I.comap (φ : R →+* R)) (hI' : I ≤ I.comap (φ.symm : R →+* R)) :
    (complNodeMap (φ.symm : R →+* R) (φ.symm ((a⁻¹ : Rˣ) : R)) (φ.symm ((b⁻¹ : Rˣ) : R))
          (inv_rel φ a b h) hI').comp (complNodeMap (φ : R →+* R) a b h hI) =
      RingHom.id (CompletedNode q I) :=
  completedNode_ringHom_ext
    ((complNodeMap_adicContinuous _ _ _ _ _).comp (complNodeMap_adicContinuous _ _ _ _ _))
    (AdicContinuous.id _) (fun r => by simp)
    (by
      rw [RingHom.comp_apply, complNodeMap_nx, map_mul, complNodeMap_coeff, complNodeMap_nx,
        ← mul_assoc, ← map_mul, ← map_mul]
      simp only [RingEquiv.coe_toRingHom, RingHom.id_apply]
      rw [← map_mul (coeff q), ← map_mul φ.symm, Units.mul_inv, map_one, map_one, one_mul])
    (by
      rw [RingHom.comp_apply, complNodeMap_ny, map_mul, complNodeMap_coeff, complNodeMap_ny,
        ← mul_assoc, ← map_mul, ← map_mul]
      simp only [RingEquiv.coe_toRingHom, RingHom.id_apply]
      rw [← map_mul (coeff q), ← map_mul φ.symm, Units.mul_inv, map_one, map_one, one_mul])

/-- The completed node automorphism attached to `(φ, a, b)` with `φ(I) = I`
(stated as the two inclusions), `a, b` units. -/
def complNodeEquiv (φ : R ≃+* R) (a b : Rˣ) (h : (a : R) * b * q = φ q)
    (hI : I ≤ I.comap (φ : R →+* R)) (hI' : I ≤ I.comap (φ.symm : R →+* R)) :
    CompletedNode q I ≃+* CompletedNode q I :=
  RingEquiv.ofRingHom (complNodeMap (φ : R →+* R) a b h hI)
    (complNodeMap (φ.symm : R →+* R) (φ.symm ((a⁻¹ : Rˣ) : R)) (φ.symm ((b⁻¹ : Rˣ) : R))
      (inv_rel φ a b h) hI')
    (complNodeMap_comp_inv φ a b h hI hI') (complNodeMap_inv_comp φ a b h hI hI')

end NodeCompletion

end GateAKernels.Task1
