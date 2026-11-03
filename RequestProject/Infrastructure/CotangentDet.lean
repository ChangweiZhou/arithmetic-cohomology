import RequestProject.Infrastructure.DetLine
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The determinant of the naive cotangent complex, and its independence of the presentation

General infrastructure: `R → S` is any map of commutative rings, with `S` nontrivial.

For a presentation `P : Algebra.Generators R S ι` (`R[X_ι] → S`, kernel `I`, `ι` finite) put

  `cotangentDetLine P := DetLine S (I/I²) (S ⊗ Ω_{R[X]/R}) = det(Ω_P ⊗ S) ⊗ det(I/I²)^∨`.

For a relative complete intersection `I/I²` is finite free and this line has rank one.

**Inclusions of presentations.** Suppose `e : ι ↪ κ`, `Q : Generators R S κ` and
`Q.val ∘ e = P.val`. The variables of `Q` outside `e(ι)` are new, and each `X_t` is congruent to a
polynomial in the old variables. `inclComplement` builds a `Complement` of the induced map of
naive cotangent complexes. Its vectors are the classes `[X_t − s_t]`, and their differentials
`dX_t − ds_t` complete `dX_ι`. The proofs are:
* the retraction `Q → P`, which shows that `I_P/I_P² → I_Q/I_Q²` is split injective;
* the congruence `q ≡ f(ρ(q))` modulo the new relations, which proves exactness;
* `∂_t` killing polynomials in the old variables.

This gives the isomorphism `inclIso : cotangentDetLine P ≃ cotangentDetLine Q`. By
`iota_gen` (in `DetLine.lean`) it is independent of every choice, i.e. of the lifts `s_t` and of
all bases.
-/

noncomputable section

open Module MvPolynomial Algebra

namespace ArithCoh.Infrastructure

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **The determinant line of the naive cotangent complex** of a presentation. -/
abbrev cotangentDetLine {ι : Type*} (P : Generators R S ι) :=
  DetLine S P.toExtension.Cotangent P.toExtension.CotangentSpace

section Inclusion

variable {ι κ : Type*} (P : Generators R S ι) (Q : Generators R S κ) {e : ι → κ}
  (hval : ∀ i, Q.val (e i) = P.val i)

/-- The inclusion of presentations `X_i ↦ X_{e i}`. -/
def inclHom : P.Hom Q := ⟨fun i => X (e i), fun i => by simp [hval]⟩

lemma inclHom_toAlgHom_X (i : ι) : (inclHom P Q hval).toAlgHom (X i) = X (e i) := by
  simp [inclHom]

/-- `u : I_P/I_P² → I_Q/I_Q²`. -/
abbrev inclU := Extension.Cotangent.map (inclHom P Q hval).toExtensionHom
/-- `v : Ω_P ⊗ S → Ω_Q ⊗ S`. -/
abbrev inclV := Extension.CotangentSpace.map (inclHom P Q hval).toExtensionHom

lemma inclV_basis [DecidableEq κ] (i : ι) :
    inclV P Q hval (P.cotangentSpaceBasis i) = Q.cotangentSpaceBasis (e i) := by
  refine Q.cotangentSpaceBasis.repr.injective (Finsupp.ext fun t => ?_)
  rw [Generators.repr_CotangentSpaceMap, Basis.repr_self, inclHom, pderiv_X]
  simp only [Pi.single_apply, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

lemma inclV_comm (x : P.toExtension.Cotangent) :
    Q.toExtension.cotangentComplex (inclU P Q hval x) =
      inclV P Q hval (P.toExtension.cotangentComplex x) :=
  (Extension.CotangentSpace.map_cotangentComplex _ x).symm

variable (he : Function.Injective e)
include he

lemma repr_inclV_e [DecidableEq κ] (z : P.toExtension.CotangentSpace) (i : ι) :
    Q.cotangentSpaceBasis.repr (inclV P Q hval z) (e i) = P.cotangentSpaceBasis.repr z i := by
  have : (Finsupp.lapply (e i) ∘ₗ Q.cotangentSpaceBasis.repr.toLinearMap ∘ₗ
      (inclV P Q hval).restrictScalars S) =
      Finsupp.lapply i ∘ₗ P.cotangentSpaceBasis.repr.toLinearMap := by
    refine P.cotangentSpaceBasis.ext fun i' => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, inclV_basis, Basis.repr_self, Finsupp.lapply_apply,
      Finsupp.single_apply, he.eq_iff]
    classical
    rw [Finsupp.single_apply]
    by_cases h : i' = i <;> simp [h, he.eq_iff]
  exact LinearMap.congr_fun this z

omit he in
lemma repr_inclV_out [DecidableEq κ] (z : P.toExtension.CotangentSpace) (t : κ)
    (ht : t ∉ Set.range e) : Q.cotangentSpaceBasis.repr (inclV P Q hval z) t = 0 := by
  have : (Finsupp.lapply t ∘ₗ Q.cotangentSpaceBasis.repr.toLinearMap ∘ₗ
      (inclV P Q hval).restrictScalars S) = 0 := by
    refine P.cotangentSpaceBasis.ext fun i' => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, inclV_basis, Basis.repr_self, Finsupp.lapply_apply,
      Finsupp.single_apply, LinearMap.zero_apply]
    rw [if_neg]; exact fun h => ht ⟨i', h⟩
  exact LinearMap.congr_fun this z

omit he in
/-- `∂_t` kills polynomials in the old variables. -/
lemma pderiv_inclHom_out [DecidableEq κ] (p : P.Ring) (t : κ) (ht : t ∉ Set.range e) :
    pderiv t ((inclHom P Q hval).toAlgHom p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, inclHom_toAlgHom_X, hp, pderiv_X, Pi.single_apply,
      if_neg (fun h => ht ⟨i, h⟩)]
    simp

omit he in
/-- The retraction `Q → P`: `X_{e i} ↦ X_i`, and a new variable `X_t ↦ s_t` (a lift of its value). -/
def retrHom (hv : ∀ i, Q.val (e i) = P.val i) : Q.Hom P := by
  classical
  exact ⟨fun t => if h : t ∈ Set.range e then X h.choose else P.σ (Q.val t),
    fun t => by
      dsimp only
      by_cases h : t ∈ Set.range e
      · rw [dif_pos h, aeval_X, ← hv, h.choose_spec]; rfl
      · rw [dif_neg h, P.aeval_val_σ]; rfl⟩

lemma retrHom_val_e (i : ι) : (retrHom P Q hval).val (e i) = X i := by
  classical
  simp only [retrHom]
  rw [dif_pos ⟨i, rfl⟩]
  congr 1
  exact he (Exists.choose_spec (⟨i, rfl⟩ : e i ∈ Set.range e))

lemma retrHom_val_out (t : κ) (ht : t ∉ Set.range e) :
    (retrHom P Q hval).val t = P.σ (Q.val t) := by
  classical
  simp only [retrHom]
  rw [dif_neg ht]

lemma retrHom_comp_inclHom :
    (retrHom P Q hval).comp (inclHom P Q hval) = Generators.Hom.id P := by
  ext i
  simp only [Generators.Hom.comp, inclHom, Generators.Hom.id]
  rw [aeval_X, retrHom_val_e P Q hval he]

lemma inclU_injective : Function.Injective (inclU P Q hval) := by
  have h : (Extension.Cotangent.map (retrHom P Q hval).toExtensionHom).restrictScalars S ∘ₗ
      inclU P Q hval = LinearMap.id := by
    rw [inclU, ← Extension.Cotangent.map_comp, ← Generators.Hom.toExtensionHom_comp,
      retrHom_comp_inclHom P Q hval he, Generators.Hom.toExtensionHom_id,
      Extension.Cotangent.map_id]
  intro x y hxy
  have := congrArg (Extension.Cotangent.map (retrHom P Q hval).toExtensionHom) hxy
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
    LinearMap.id_coe, id_eq] at hx hy
  rw [← hx, ← hy]; exact this

end Inclusion

/-! ### The complement of an inclusion of presentations -/

section Complement

variable {ι κ : Type*} (P : Generators R S ι) (Q : Generators R S κ) {e : ι → κ}
  (hval : ∀ i, Q.val (e i) = P.val i) (he : Function.Injective e) [Finite κ]

/-- **The data of the new variables** of an inclusion `e : ι ↪ κ` of presentations: an
enumeration `idx` of `κ ∖ e(ι)` and, for each new variable, a lift `lift j ∈ R[X_ι]` of its
value. The comparison isomorphism does not depend on this datum (`inclIso_gen`); it is a
parameter so that explicit computations may choose convenient lifts. -/
structure NewVars (e : ι → κ) where
  /-- The number of new variables. -/
  m : ℕ
  /-- Their enumeration. -/
  idx : Fin m → κ
  out : ∀ j, idx j ∉ Set.range e
  inj : Function.Injective idx
  surj : ∀ t, t ∉ Set.range e → ∃ j, idx j = t
  /-- Lifts of the values of the new variables to the old polynomial ring. -/
  lift : Fin m → P.Ring
  lift_val : ∀ j, aeval P.val (lift j) = Q.val (idx j)

/-- The number of new variables. -/
abbrev nNew (e : ι → κ) : ℕ := Nat.card {t : κ // t ∉ Set.range e}

/-- The new variables, enumerated. -/
def newIdx (e : ι → κ) (j : Fin (nNew e)) : κ :=
  ((Finite.equivFin {t : κ // t ∉ Set.range e}).symm j).1

lemma newIdx_out (j : Fin (nNew e)) : newIdx e j ∉ Set.range e :=
  ((Finite.equivFin {t : κ // t ∉ Set.range e}).symm j).2

lemma newIdx_injective : Function.Injective (newIdx e) := fun a b h =>
  (Finite.equivFin {t : κ // t ∉ Set.range e}).symm.injective (Subtype.ext h)

lemma exists_newIdx (t : κ) (ht : t ∉ Set.range e) : ∃ j, newIdx e j = t :=
  ⟨Finite.equivFin {t : κ // t ∉ Set.range e} ⟨t, ht⟩, by simp [newIdx]⟩

/-- The default datum: Mathlib's enumeration and the section `P.σ`. -/
def defaultNewVars : NewVars P Q e where
  m := nNew e
  idx := newIdx e
  out := newIdx_out
  inj := newIdx_injective
  surj := exists_newIdx
  lift j := P.σ (Q.val (newIdx e j))
  lift_val j := P.aeval_val_σ _

variable (D : NewVars P Q e)

/-- The new relation `X_t − s_t`. -/
def newRel (j : Fin D.m) : Q.Ring :=
  X (D.idx j) - (inclHom P Q hval).toAlgHom (D.lift j)

lemma newRel_mem (j : Fin D.m) : newRel P Q hval D j ∈ Q.toExtension.ker := by
  have h1 := (inclHom P Q hval).algebraMap_toAlgHom (D.lift j)
  rw [D.lift_val] at h1
  rw [Extension.ker, RingHom.mem_ker, newRel, map_sub]
  simp only [Generators.toExtension_Ring, Generators.algebraMap_eq]
  change aeval Q.val (X _) - aeval Q.val _ = 0
  rw [aeval_X, h1]
  simp

/-- The classes `[X_t − s_t] ∈ I_Q/I_Q²`. -/
def newCls (j : Fin D.m) : Q.toExtension.Cotangent :=
  Extension.Cotangent.mk ⟨newRel P Q hval D j, newRel_mem P Q hval D j⟩

/-- The `dX_t`-coordinates for the new variables. -/
def newCoordF : Q.toExtension.CotangentSpace →ₗ[S] (Fin D.m → S) :=
  LinearMap.pi fun j => Finsupp.lapply (D.idx j) ∘ₗ Q.cotangentSpaceBasis.repr.toLinearMap

@[simp] lemma newCoordF_apply (y : Q.toExtension.CotangentSpace) (j : Fin D.m) :
    newCoordF P Q D y j = Q.cotangentSpaceBasis.repr y (D.idx j) := rfl

lemma newCoordF_inclV (z : P.toExtension.CotangentSpace) :
    newCoordF P Q D (inclV P Q hval z) = 0 := by
  classical
  funext j
  exact repr_inclV_out P Q hval z _ (D.out j)

lemma newCoordF_newCls (j : Fin D.m) :
    newCoordF P Q D (Q.toExtension.cotangentComplex (newCls P Q hval D j)) = Pi.single j 1 := by
  classical
  funext j'
  rw [newCoordF_apply, newCls, Extension.cotangentComplex_mk,
    Generators.cotangentSpaceBasis_repr_one_tmul]
  simp only [newRel, map_sub]
  rw [pderiv_inclHom_out P Q hval _ _ (D.out j'), map_zero, sub_zero, pderiv_X, Pi.single_apply,
    Pi.single_apply]
  by_cases h : j' = j
  · subst h; simp
  · rw [if_neg (fun h' => h (D.inj h').symm), if_neg h, map_zero]

/-- The lift of an arbitrary variable: `X_{e i} ↦ X_i`-compatible, `X_{idx j} ↦ lift j`. -/
def liftOf (t : κ) : P.Ring := by
  classical
  exact if h : ∃ j, D.idx j = t then D.lift h.choose else P.σ (Q.val t)

lemma liftOf_val (t : κ) : aeval P.val (liftOf P Q D t) = Q.val t := by
  classical
  simp only [liftOf]
  split_ifs with h
  · rw [D.lift_val, h.choose_spec]
  · exact P.aeval_val_σ _

lemma liftOf_idx (j : Fin D.m) : liftOf P Q D (D.idx j) = D.lift j := by
  classical
  simp only [liftOf]
  rw [dif_pos ⟨j, rfl⟩]
  congr 1
  exact D.inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', D.idx j' = D.idx j))

/-- The retraction `Q → P` attached to the datum. -/
def retrD : Q.Hom P := by
  classical
  exact ⟨fun t => if h : t ∈ Set.range e then X h.choose else liftOf P Q D t,
    fun t => by
      dsimp only
      by_cases h : t ∈ Set.range e
      · rw [dif_pos h, aeval_X, ← hval, h.choose_spec]; rfl
      · rw [dif_neg h, liftOf_val]; rfl⟩

include he

lemma retrD_val_e (i : ι) : (retrD P Q hval D).val (e i) = X i := by
  classical
  simp only [retrD]
  rw [dif_pos ⟨i, rfl⟩]
  congr 1
  exact he (Exists.choose_spec (⟨i, rfl⟩ : e i ∈ Set.range e))

lemma retrD_val_idx (j : Fin D.m) : (retrD P Q hval D).val (D.idx j) = D.lift j := by
  classical
  simp only [retrD]
  rw [dif_neg (D.out j), liftOf_idx]

lemma inclV_injective : Function.Injective (inclV P Q hval) := by
  classical
  intro z z' h
  refine P.cotangentSpaceBasis.ext_elem fun i => ?_
  rw [← repr_inclV_e P Q hval he, ← repr_inclV_e P Q hval he, h]

lemma ker_newCoordF (y : Q.toExtension.CotangentSpace) (hy : newCoordF P Q D y = 0) :
    ∃ z, inclV P Q hval z = y := by
  classical
  have : Finite ι := Finite.of_injective e he
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i, Q.cotangentSpaceBasis.repr y (e i) • P.cotangentSpaceBasis i, ?_⟩
  refine Q.cotangentSpaceBasis.ext_elem fun t => ?_
  by_cases ht : t ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ht
    rw [repr_inclV_e P Q hval he]
    simp [Finsupp.single_apply]
  · rw [repr_inclV_out P Q hval _ _ ht]
    obtain ⟨j, rfl⟩ := D.surj t ht
    exact (congrFun hy j).symm

omit he in
lemma retrD_mem_ker (q : Q.Ring) (hq : q ∈ Q.toExtension.ker) :
    (retrD P Q hval D).toAlgHom q ∈ P.toExtension.ker := by
  have h1 := (retrD P Q hval D).algebraMap_toAlgHom q
  rw [Extension.ker, RingHom.mem_ker] at hq ⊢
  simp only [Generators.toExtension_Ring, Generators.algebraMap_eq] at hq ⊢
  change aeval P.val _ = 0
  rw [h1]
  change algebraMap S S (aeval Q.val q) = 0
  change aeval Q.val q = 0 at hq
  rw [hq, map_zero]

/-- The congruence `q ≡ f(ρ(q))` modulo the new relations. -/
lemma sub_mem_span_newRel (q : Q.Ring) :
    q - (inclHom P Q hval).toAlgHom ((retrD P Q hval D).toAlgHom q) ∈
      Ideal.span (Set.range (newRel P Q hval D)) := by
  set J := Ideal.span (Set.range (newRel P Q hval D))
  have hAlg : ((Ideal.Quotient.mkₐ R J).comp
      ((inclHom P Q hval).toAlgHom.comp (retrD P Q hval D).toAlgHom)) =
        Ideal.Quotient.mkₐ R J := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp only [AlgHom.comp_apply, Generators.Hom.toAlgHom_X, Ideal.Quotient.mkₐ_eq_mk]
    by_cases ht : t ∈ Set.range e
    · obtain ⟨i, rfl⟩ := ht
      rw [retrD_val_e P Q hval he D, inclHom_toAlgHom_X]
    · obtain ⟨j, rfl⟩ := D.surj t ht
      rw [retrD_val_idx P Q hval he D]
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (Ideal.subset_span ⟨j, rfl⟩)
  have := congrArg (fun φ => φ q) hAlg
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this.symm

lemma ker_newCoordE (x : Q.toExtension.Cotangent)
    (hx : newCoordF P Q D (Q.toExtension.cotangentComplex x) = 0) :
    ∃ w, inclU P Q hval w = x := by
  obtain ⟨⟨q, hq⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (sub_mem_span_newRel P Q hval he D q)
  set fρq := (inclHom P Q hval).toAlgHom ((retrD P Q hval D).toAlgHom q)
  have hf : fρq ∈ Q.toExtension.ker := by
    have e1 : fρq = (show Q.Ring from q) - ∑ j, a j * newRel P Q hval D j := by rw [ha]; ring
    rw [e1]
    exact Q.toExtension.ker.sub_mem hq
      (Q.toExtension.ker.sum_mem fun j _ =>
        Q.toExtension.ker.mul_mem_left _ (newRel_mem P Q hval D j))
  set w : P.toExtension.Cotangent :=
    Extension.Cotangent.mk ⟨(retrD P Q hval D).toAlgHom q, retrD_mem_ker P Q hval D q hq⟩
  have h1 : inclU P Q hval w = Extension.Cotangent.mk ⟨fρq, hf⟩ := by
    rw [inclU, Extension.Cotangent.map_mk]; rfl
  have h2 : Extension.Cotangent.mk ⟨q, hq⟩ =
      inclU P Q hval w + ∑ j, algebraMap Q.Ring S (a j) • newCls P Q hval D j := by
    rw [h1, ← sub_eq_iff_eq_add', ← map_sub]
    have : (⟨q, hq⟩ - ⟨fρq, hf⟩ : Q.toExtension.ker) =
        ∑ j, a j • (⟨newRel P Q hval D j, newRel_mem P Q hval D j⟩ : Q.toExtension.ker) := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
      exact ha.symm
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, algebraMap_smul]
    rfl
  have h3 : ∀ j, algebraMap Q.Ring S (a j) = 0 := by
    intro j
    have := congrFun (congrArg (fun y => newCoordF P Q D (Q.toExtension.cotangentComplex y)) h2) j
    simp only [map_add, map_sum, map_smul, inclV_comm, newCoordF_inclV, newCoordF_newCls] at this
    rw [hx] at this
    simpa [Pi.single_apply] using this.symm
  refine ⟨w, ?_⟩
  rw [h2]
  simp [h3]

/-- **The complement of an inclusion of presentations**, attached to a datum of new variables. -/
def inclComplementOf : Complement (inclU P Q hval) (inclV P Q hval)
    Q.toExtension.cotangentComplex D.m where
  sE :=
    { ℓ := newCls P Q hval D
      π := newCoordF P Q D ∘ₗ Q.toExtension.cotangentComplex
      π_u := fun x => by
        simp only [LinearMap.coe_comp, Function.comp_apply, inclV_comm, newCoordF_inclV]
      π_ℓ := newCoordF_newCls P Q hval D
      ker := ker_newCoordE P Q hval he D
      inj := inclU_injective P Q hval he }
  sF :=
    { ℓ := fun j => Q.toExtension.cotangentComplex (newCls P Q hval D j)
      π := newCoordF P Q D
      π_u := newCoordF_inclV P Q hval D
      π_ℓ := newCoordF_newCls P Q hval D
      ker := ker_newCoordF P Q hval he D
      inj := inclV_injective P Q hval he }
  ℓ_eq _ := rfl
  π_d _ := rfl

omit D in
/-- The complement attached to the default datum. -/
abbrev inclComplement := inclComplementOf P Q hval he (defaultNewVars P Q (e := e))

omit D in
theorem hasComplement_incl :
    HasComplement (inclU P Q hval) (inclV P Q hval) Q.toExtension.cotangentComplex :=
  ⟨_, ⟨inclComplement P Q hval he⟩⟩

end Complement

/-! ### The comparison isomorphisms -/

section Iso

variable [Nontrivial S]

instance cotangentSpace_finite {ι : Type*} [Finite ι] (P : Generators R S ι) :
    Module.Finite S P.toExtension.CotangentSpace :=
  .of_basis P.cotangentSpaceBasis

variable {ι κ : Type*} [Finite ι] [Finite κ] (P : Generators R S ι) (Q : Generators R S κ)
  {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) (he : Function.Injective e)

include hval he

/-- If `I_P/I_P²` is finite free, so is `I_Q/I_Q²`. -/
theorem cotangent_free_of_incl [Module.Free S P.toExtension.Cotangent]
    [Module.Finite S P.toExtension.Cotangent] :
    Module.Free S Q.toExtension.Cotangent ∧ Module.Finite S Q.toExtension.Cotangent :=
  let b := (inclComplement P Q hval he).sE.basis (Module.finBasis S P.toExtension.Cotangent)
  ⟨.of_basis b, .of_basis b⟩

/-- **The comparison isomorphism of an inclusion of presentations.** -/
def inclIso [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent] :
    cotangentDetLine P ≃ₗ[S] cotangentDetLine Q :=
  iotaEquiv (hasComplement_incl P Q hval he)

/-- `inclIso` is the adapted-basis map, for **every** choice of lifts and bases. -/
theorem inclIso_gen [Module.Free S P.toExtension.Cotangent]
    [Module.Finite S P.toExtension.Cotangent]
    {m : ℕ} (C : Complement (inclU P Q hval) (inclV P Q hval) Q.toExtension.cotangentComplex m)
    (eb : Basis (Fin (finrank S P.toExtension.Cotangent)) S P.toExtension.Cotangent)
    (fb : Basis (Fin (finrank S P.toExtension.CotangentSpace)) S P.toExtension.CotangentSpace) :
    inclIso P Q hval he (gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) :=
  iotaEquiv_gen _ C eb fb

end Iso

/-! ### Transitivity, joint presentations and the cocycle condition -/

section Cocycle

variable [Nontrivial S]

variable {ι κ τ : Type*} [Finite ι] [Finite κ] [Finite τ] (P : Generators R S ι)
  (Q : Generators R S κ) (T : Generators R S τ)

lemma inclHom_comp {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) {e₂ : κ → τ}
    (hv₂ : ∀ k, T.val (e₂ k) = Q.val k) {e₃ : ι → τ} (hv₃ : ∀ i, T.val (e₃ i) = P.val i)
    (h₃ : ∀ i, e₃ i = e₂ (e i)) :
    (inclHom Q T hv₂).comp (inclHom P Q hval) = inclHom P T hv₃ := by
  ext i
  simp [inclHom, h₃]

lemma inclU_comp {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) {e₂ : κ → τ}
    (hv₂ : ∀ k, T.val (e₂ k) = Q.val k) {e₃ : ι → τ} (hv₃ : ∀ i, T.val (e₃ i) = P.val i)
    (h₃ : ∀ i, e₃ i = e₂ (e i)) :
    inclU P T hv₃ = inclU Q T hv₂ ∘ₗ inclU P Q hval := by
  rw [inclU, ← inclHom_comp P Q T hval hv₂ hv₃ h₃, Generators.Hom.toExtensionHom_comp,
    Extension.Cotangent.map_comp]
  rfl

lemma inclV_comp {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) {e₂ : κ → τ}
    (hv₂ : ∀ k, T.val (e₂ k) = Q.val k) {e₃ : ι → τ} (hv₃ : ∀ i, T.val (e₃ i) = P.val i)
    (h₃ : ∀ i, e₃ i = e₂ (e i)) :
    inclV P T hv₃ = inclV Q T hv₂ ∘ₗ inclV P Q hval := by
  rw [inclV, ← inclHom_comp P Q T hval hv₂ hv₃ h₃, Generators.Hom.toExtensionHom_comp,
    Extension.CotangentSpace.map_comp]
  rfl

/-- **Transitivity** of the comparison isomorphisms along towers of inclusions. -/
theorem inclIso_trans {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) (he : Function.Injective e)
    {e₂ : κ → τ} (hv₂ : ∀ k, T.val (e₂ k) = Q.val k) (he₂ : Function.Injective e₂)
    {e₃ : ι → τ} (hv₃ : ∀ i, T.val (e₃ i) = P.val i) (he₃ : Function.Injective e₃)
    (h₃ : ∀ i, e₃ i = e₂ (e i))
    [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
    [Module.Free S Q.toExtension.Cotangent] [Module.Finite S Q.toExtension.Cotangent] :
    inclIso P T hv₃ he₃ = (inclIso P Q hval he).trans (inclIso Q T hv₂ he₂) := by
  have hcomm : ∀ x, T.toExtension.cotangentComplex (inclU Q T hv₂ x) =
      inclV Q T hv₂ (Q.toExtension.cotangentComplex x) := inclV_comm Q T hv₂
  have h12 := (hasComplement_incl P Q hval he).comp (hasComplement_incl Q T hv₂ he₂) hcomm
  refine LinearEquiv.ext fun φ => ?_
  simp only [inclIso, LinearEquiv.trans_apply, iotaEquiv_apply]
  rw [iota_congr (inclU_comp P Q T hval hv₂ hv₃ h₃) (inclV_comp P Q T hval hv₂ hv₃ h₃)
    (hasComplement_incl P T hv₃ he₃) h12,
    iota_comp (hasComplement_incl P Q hval he) (hasComplement_incl Q T hv₂ he₂) hcomm h12]
  rfl

variable {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [Finite ι₂] [Finite ι₃] (P₁ : Generators R S ι₁)
  (P₂ : Generators R S ι₂) (P₃ : Generators R S ι₃)
  [Module.Free S P₁.toExtension.Cotangent] [Module.Finite S P₁.toExtension.Cotangent]
  [Module.Free S P₂.toExtension.Cotangent] [Module.Finite S P₂.toExtension.Cotangent]
  [Module.Free S P₃.toExtension.Cotangent] [Module.Finite S P₃.toExtension.Cotangent]

/-- The joint presentation `R[X_{ι₁} ⊔ X_{ι₂}] → S`. -/
abbrev joint : Generators R S (ι₁ ⊕ ι₂) := P₁.extend P₂.val

/-- **The canonical isomorphism between the cotangent determinant lines of two
presentations**, through their joint presentation. -/
def canonicalIso : cotangentDetLine P₁ ≃ₗ[S] cotangentDetLine P₂ :=
  (inclIso P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl) Sum.inl_injective).trans
    (inclIso P₂ (joint P₁ P₂) (e := Sum.inr) (fun _ => rfl) Sum.inr_injective).symm

/-- `canonicalIso` can be computed through any presentation `T` containing the joint one. -/
theorem canonicalIso_eq_via (T : Generators R S τ) {b : ι₁ ⊕ ι₂ → τ}
    (hb : ∀ x, T.val (b x) = (joint P₁ P₂).val x) (hbi : Function.Injective b)
    {a₁ : ι₁ → τ} (ha₁ : ∀ i, T.val (a₁ i) = P₁.val i) (ha₁i : Function.Injective a₁)
    (h₁ : ∀ i, a₁ i = b (Sum.inl i))
    {a₂ : ι₂ → τ} (ha₂ : ∀ i, T.val (a₂ i) = P₂.val i) (ha₂i : Function.Injective a₂)
    (h₂ : ∀ i, a₂ i = b (Sum.inr i)) :
    canonicalIso P₁ P₂ = (inclIso P₁ T ha₁ ha₁i).trans (inclIso P₂ T ha₂ ha₂i).symm := by
  have hJ := cotangent_free_of_incl P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl)
    Sum.inl_injective
  haveI := hJ.1; haveI := hJ.2
  rw [inclIso_trans P₁ (joint P₁ P₂) T (e := Sum.inl) (fun _ => rfl) Sum.inl_injective hb hbi
      ha₁ ha₁i h₁,
    inclIso_trans P₂ (joint P₁ P₂) T (e := Sum.inr) (fun _ => rfl) Sum.inr_injective hb hbi
      ha₂ ha₂i h₂]
  refine LinearEquiv.ext fun φ => ?_
  simp [canonicalIso]

/-- **The cocycle condition.** -/
theorem canonicalIso_trans :
    (canonicalIso P₁ P₂).trans (canonicalIso P₂ P₃) = canonicalIso P₁ P₃ := by
  let T := joint (joint P₁ P₂) P₃
  have e12 := canonicalIso_eq_via P₁ P₂ T (b := Sum.inl) (fun _ => rfl) Sum.inl_injective
    (a₁ := fun i => Sum.inl (Sum.inl i)) (fun _ => rfl)
    (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl)
    (a₂ := fun i => Sum.inl (Sum.inr i)) (fun _ => rfl)
    (Sum.inl_injective.comp Sum.inr_injective) (fun _ => rfl)
  have e23 := canonicalIso_eq_via P₂ P₃ T (b := Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr)
    (by rintro (i | i) <;> rfl)
    (Sum.elim_injective.mpr ⟨Sum.inl_injective.comp Sum.inr_injective, Sum.inr_injective,
      fun _ _ => Sum.inl_ne_inr⟩)
    (a₁ := fun i => Sum.inl (Sum.inr i)) (fun _ => rfl)
    (Sum.inl_injective.comp Sum.inr_injective) (fun _ => rfl)
    (a₂ := Sum.inr) (fun _ => rfl) Sum.inr_injective (fun _ => rfl)
  have e13 := canonicalIso_eq_via P₁ P₃ T (b := Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr)
    (by rintro (i | i) <;> rfl)
    (Sum.elim_injective.mpr ⟨Sum.inl_injective.comp Sum.inl_injective, Sum.inr_injective,
      fun _ _ => Sum.inl_ne_inr⟩)
    (a₁ := fun i => Sum.inl (Sum.inl i)) (fun _ => rfl)
    (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl)
    (a₂ := Sum.inr) (fun _ => rfl) Sum.inr_injective (fun _ => rfl)
  rw [e12, e23, e13]
  refine LinearEquiv.ext fun φ => ?_
  simp

/-- `canonicalIso P P = id`. -/
theorem canonicalIso_self : canonicalIso P₁ P₁ = LinearEquiv.refl S _ := by
  refine LinearEquiv.ext fun φ => ?_
  have := congrArg (fun f => f φ) (canonicalIso_trans P₁ P₁ P₁)
  simp only [LinearEquiv.trans_apply] at this
  have hinj := (canonicalIso P₁ P₁).injective
  exact hinj this

end Cocycle

end ArithCoh.Infrastructure
