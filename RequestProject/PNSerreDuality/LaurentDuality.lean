module

public import RequestProject.PNSerreDuality.LaurentRetraction
public import RequestProject.PNSerreDuality.MatrixPerfectness
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Derived Serre duality for a single twist on `ℙᴺ`, in Laurent coordinates

For `N ≥ 1` and complementary degrees `a + b = -N - 1`, the trace chain map

`laurentTraceMap R N a b : laurentCx R N b ⟶ dualCx (laurentCx R N a) N`

is a **quasi-isomorphism** (`laurentTraceMap_quasiIso`), over an arbitrary commutative ring `R`.

Proof. Both sides are homotopy equivalent to harmonic complexes concentrated in degrees `0`
and `N` (`laurentRetraction`, transported to the dual by `dualCxHomotopyEquiv`). The composite
of the trace map with these equivalences is a map of complexes with zero differential whose
components are the monomial residue pairings

`H⁰(O(b)) × H^N(O(a)) → R` and `H^N(O(b)) × H⁰(O(a)) → R`, `(X^β, X^α) ↦ [α + β = -𝟙]`.

The reflection `β ↦ -𝟙 - β` matches the monomial bases, so both are perfect
(`dualBasisEquivalence_eq_pairing`), and the composite is an isomorphism of complexes. Two out
of three for quasi-isomorphisms finishes the proof.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### Monomial bases of the harmonic terms -/

variable (R N) in
/-- The monomial basis of the global sections of `O(n)`. -/
def h0Basis (n : ℤ) : Module.Basis (polyFin N n) R (H0sub R N n) :=
  Module.Basis.span (linearIndependent_H0 n)

variable (R N) in
/-- The monomial basis of the all-negative top classes of `O(n)`. -/
def hNBasis (n : ℤ) : Module.Basis (negFin N n) R (HNsub R N n) :=
  Module.Basis.span (linearIndependent_HN n)

lemma h0Basis_apply (n : ℤ) (β : polyFin N n) :
    (h0Basis R N n β : (constSys (Fin (N + 1)) R).Cochain) = constC (Finsupp.single β.1 1) :=
  Module.Basis.span_apply _ _

lemma hNBasis_apply (n : ℤ) (α : negFin N n) :
    (hNBasis R N n α : (constSys (Fin (N + 1)) R).Cochain) = topC (Finsupp.single α.1 1) :=
  Module.Basis.span_apply _ _

/-! ### The residue coefficient of a product of monomials -/

lemma toLaurentAlg_single (α : Fin (N + 1) → ℤ) (r : R) :
    toLaurentAlg (Finsupp.single α r) = AddMonoidAlgebra.single α r := rfl

lemma laurentTrace_single (α β : Fin (N + 1) → ℤ) :
    laurentTrace (Finsupp.single α (1 : R)) (Finsupp.single β 1) =
      if α + β = topExp N then 1 else 0 := by
  unfold laurentTrace
  rw [toLaurentAlg_single, toLaurentAlg_single, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.single_apply]

lemma pre_top : pre N N = (univ : Finset (Fin (N + 1))) := by
  ext i
  simp only [mem_pre, mem_univ, iff_true]
  exact Nat.lt_succ_iff.1 i.2

lemma suf_zero' : suf N 0 = (univ : Finset (Fin (N + 1))) := by
  ext i
  simp

lemma card_suf_top : (suf N N).card = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.last N, ?_⟩
  ext i
  simp only [mem_suf, mem_singleton, Fin.ext_iff, Fin.val_last]
  have := i.2
  omega

lemma card_pre_zero : (pre N 0).card = 1 := by
  rw [card_pre (Nat.zero_le N)]

/-! ### Perfectness of the two monomial pairings -/

/-- `H⁰(O(b)) → Hom(H^N(O(a)), R)` is bijective. -/
theorem bijective_pairing_zero {a b : ℤ} (hab : a + b = -(N : ℤ) - 1)
    {U V : Submodule R (constSys (Fin (N + 1)) R).Cochain} {p : ℕ}
    (hU : U = H0sub R N b) (hV : V = HNsub R N a) (hp : N = p)
    (f : U →ₗ[R] Module.Dual R V) (hf : ∀ y x, f y x = laurentPairing p x.1 y.1) :
    Function.Bijective f := by
  subst hU hV hp
  let bM : Module.Basis (polyFin N b) R (HNsub R N a) :=
    (hNBasis R N a).reindex (reflectEquiv hab).symm
  let B : HNsub R N a →ₗ[R] H0sub R N b →ₗ[R] R :=
    (laurentPairingBilin R N N).compl₁₂ (HNsub R N a).subtype (H0sub R N b).subtype
  have hB : ∀ i j, B (bM i) (h0Basis R N b j) = if i = j then 1 else 0 := by
    intro i j
    change laurentPairing N (bM i : (constSys (Fin (N + 1)) R).Cochain)
      (h0Basis R N b j : (constSys (Fin (N + 1)) R).Cochain) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hNBasis_apply, h0Basis_apply,
      reflectEquiv_apply]
    unfold laurentPairing
    rw [pre_top, topC_univ, constC, if_pos card_suf_top, laurentTrace_single]
    simp only [add_eq_topExp_iff]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg]
      intro h
      exact hij (Subtype.ext (reflect_injective h))
  have key := dualBasisEquivalence_eq_pairing bM (h0Basis R N b) B hB
  have hfB : f = B.flip := by
    ext y x
    rw [hf]
    rfl
  rw [hfB, ← key]
  exact (dualBasisEquivalence bM (h0Basis R N b)).bijective

/-- `H^N(O(b)) → Hom(H⁰(O(a)), R)` is bijective. -/
theorem bijective_pairing_top {a b : ℤ} (hab : a + b = -(N : ℤ) - 1)
    {U V : Submodule R (constSys (Fin (N + 1)) R).Cochain} {p : ℕ}
    (hU : U = HNsub R N b) (hV : V = H0sub R N a) (hp : p = 0)
    (f : U →ₗ[R] Module.Dual R V) (hf : ∀ y x, f y x = laurentPairing p x.1 y.1) :
    Function.Bijective f := by
  subst hU hV hp
  have hba : b + a = -(N : ℤ) - 1 := by omega
  let bN : Module.Basis (polyFin N a) R (HNsub R N b) :=
    (hNBasis R N b).reindex (reflectEquiv hba).symm
  let B : H0sub R N a →ₗ[R] HNsub R N b →ₗ[R] R :=
    (laurentPairingBilin R N 0).compl₁₂ (H0sub R N a).subtype (HNsub R N b).subtype
  have hB : ∀ i j, B (h0Basis R N a i) (bN j) = if i = j then 1 else 0 := by
    intro i j
    change laurentPairing 0 (h0Basis R N a i : (constSys (Fin (N + 1)) R).Cochain)
      (bN j : (constSys (Fin (N + 1)) R).Cochain) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hNBasis_apply, h0Basis_apply,
      reflectEquiv_apply]
    unfold laurentPairing
    rw [suf_zero', topC_univ, constC, if_pos card_pre_zero, laurentTrace_single]
    simp only [add_eq_topExp_iff, reflect_reflect]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg]
      intro h
      exact hij (Subtype.ext h)
  have key := dualBasisEquivalence_eq_pairing (h0Basis R N a) bN B hB
  have hfB : f = B.flip := by
    ext y x
    rw [hf]
    rfl
  rw [hfB, ← key]
  exact (dualBasisEquivalence (h0Basis R N a) bN).bijective

/-- A linear map between zero modules is bijective. -/
theorem bijective_of_bot {U V : Submodule R (constSys (Fin (N + 1)) R).Cochain}
    (hU : U = ⊥) (hV : V = ⊥) (f : U →ₗ[R] Module.Dual R V) : Function.Bijective f := by
  subst hU hV
  refine ⟨fun y y' _ => Subsingleton.elim y y', fun φ => ⟨0, ?_⟩⟩
  ext x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-! ### The quasi-isomorphism -/

lemma harmonicTerm_zero (n : ℤ) : harmonicTerm R N n 0 = H0sub R N n := if_pos rfl

lemma harmonicTerm_top (hN : 0 < N) (n : ℤ) : harmonicTerm R N n N = HNsub R N n := by
  unfold harmonicTerm
  rw [if_neg (by omega), if_pos rfl]

lemma harmonicTerm_other {n k : ℤ} (h0 : k ≠ 0) (hN : k ≠ N) : harmonicTerm R N n k = ⊥ := by
  unfold harmonicTerm
  rw [if_neg h0, if_neg hN]

variable (R N) in
/-- The trace map read on the harmonic subcomplexes. -/
def harmonicTraceMap (a b : ℤ) :
    (harmonicCx R N b).complex ⟶ dualCx (harmonicCx R N a).complex N :=
  harmonicIncl R N b ≫ laurentTraceMap R N a b ≫ dualCxMap (harmonicIncl R N a)

lemma harmonicTraceMap_apply (a b k : ℤ) (y : harmonicTerm R N b k)
    (x : harmonicTerm R N a (N - k)) :
    ((harmonicTraceMap R N a b).f k).hom y x = laurentPairing (N - k).toNat x.1 y.1 := rfl

/-- **On harmonic subcomplexes the trace map is an isomorphism of complexes.** -/
theorem harmonicTraceMap_isIso (hN : 0 < N) {a b : ℤ} (hab : a + b = -(N : ℤ) - 1) :
    IsIso (harmonicTraceMap R N a b) := by
  have hcomp : ∀ k, IsIso ((harmonicTraceMap R N a b).f k) := by
    intro k
    rw [ConcreteCategory.isIso_iff_bijective]
    have hf := harmonicTraceMap_apply (R := R) (N := N) a b k
    by_cases h0 : k = 0
    · subst h0
      exact bijective_pairing_zero hab (harmonicTerm_zero b)
        (by rw [sub_zero]; exact harmonicTerm_top hN a) (by simp) _ hf
    by_cases hkN : k = N
    · subst hkN
      exact bijective_pairing_top hab (harmonicTerm_top hN b)
        (by rw [sub_self]; exact harmonicTerm_zero a) (by simp) _ hf
    exact bijective_of_bot (harmonicTerm_other h0 hkN)
      (harmonicTerm_other (by omega) (by omega)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Derived Serre duality for one twist, Laurent model.** For `N ≥ 1` and
`a + b = -N - 1`, the trace chain map `C(O(b)) → Hom(C(O(a)), R)[-N]` is a quasi-isomorphism. -/
theorem laurentTraceMap_quasiIso (hN : 0 < N) {a b : ℤ} (hab : a + b = -(N : ℤ) - 1) :
    QuasiIso (laurentTraceMap R N a b) := by
  haveI := harmonicTraceMap_isIso (R := R) hN hab
  haveI : QuasiIso (harmonicIncl R N b) := (laurentRetraction R N hN b).quasiIso_inv
  haveI : QuasiIso (dualCxMap (N := N) (harmonicIncl R N a)) :=
    (dualCxHomotopyEquiv (N := N) (laurentRetraction R N hN a)).quasiIso_inv
  haveI : QuasiIso (harmonicIncl R N b ≫ laurentTraceMap R N a b ≫
      dualCxMap (harmonicIncl R N a)) := by
    change QuasiIso (harmonicTraceMap R N a b)
    infer_instance
  haveI := quasiIso_of_comp_left (harmonicIncl R N b)
    (laurentTraceMap R N a b ≫ dualCxMap (harmonicIncl R N a))
  exact quasiIso_of_comp_right (laurentTraceMap R N a b) (dualCxMap (harmonicIncl R N a))

end ArithCoh.PNSerre
