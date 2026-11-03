import RequestProject.Infrastructure.DetLine
import Mathlib.LinearAlgebra.Basis.Exact
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Determinant lines under a change of rings

General infrastructure: `B → B'` is a map of nontrivial commutative rings.

Let `E`, `F` be finite free `B`-modules, `E'`, `F'` finite free `B'`-modules, and
`u : E → E'`, `v : F → F'` `B`-linear maps (the targets viewed as `B`-modules), with
`d : E' → F'`. A `ComplementBC u v d m` asks for the following data:
* the `B'`-linear spans of `u(E)` and `v(F)` are free on the images of `B`-bases;
* `m` vectors `ℓ` complete `u(E)`, and `d ∘ ℓ` complete `v(F)`;
* compatible coordinates `πF ∘ d = πE`.

* `iotaBC : DetLine B E F →ₛₗ[algebraMap B B'] DetLine B' E' F'` is the induced semilinear map.
  `iotaBC_gen`: it sends `gen eb fb` to the adapted generator, for **every** complement.
* `iotaBCEquiv : B' ⊗[B] DetLine B E F ≃ₗ[B'] DetLine B' E' F'` is the base-change isomorphism
  of determinant lines.

This is the form in which localisation (`B' = B_g`) and base change of presentations act on the
determinant of the cotangent complex.
-/

noncomputable section

open Module TensorProduct

namespace ArithCoh.Infrastructure

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
variable {N M : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B' M]
  [Module B M] [IsScalarTower B B' M]

variable (B') in
/-- A splitting of `u : N → M` over the ring change `B → B'`. -/
structure SplitBC (u : N →ₗ[B] M) (m : ℕ) where
  /-- The complementary vectors. -/
  ℓ : Fin m → M
  /-- Their coordinates. -/
  π : M →ₗ[B'] (Fin m → B')
  π_u : ∀ x, π (u x) = 0
  π_ℓ : ∀ j, π (ℓ j) = Pi.single j 1
  ker : ∀ x, π x = 0 → x ∈ Submodule.span B' (Set.range u)
  indep : ∀ {a : ℕ} (b : Basis (Fin a) B N), LinearIndependent B' (u ∘ b)

namespace SplitBC

variable {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m)

lemma u_eq_sum {a : ℕ} (b : Basis (Fin a) B N) (y : N) :
    u y = ∑ i, algebraMap B B' (b.repr y i) • u (b i) := by
  conv_lhs => rw [← b.sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, algebraMap_smul]

lemma linearIndependent {a : ℕ} (b : Basis (Fin a) B N) :
    LinearIndependent B' (Fin.append (u ∘ b) s.ℓ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply] at hg
  have hπ := congrArg s.π hg
  simp only [map_add, map_sum, map_smul, s.π_u, s.π_ℓ, smul_zero, Finset.sum_const_zero,
    zero_add, map_zero] at hπ
  have hr : ∀ k, g (Fin.natAdd a k) = 0 := by
    intro k
    have := congrFun hπ k
    simpa [Finset.sum_apply, Pi.single_apply] using this
  simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at hg
  have hl : ∀ i, g (Fin.castAdd m i) = 0 :=
    (Fintype.linearIndependent_iff.mp (s.indep b)) _ (by simpa using hg)
  intro i
  refine Fin.addCases (fun i => hl i) (fun k => hr k) i

lemma span_eq {a : ℕ} (b : Basis (Fin a) B N) :
    ⊤ ≤ Submodule.span B' (Set.range (Fin.append (u ∘ b) s.ℓ)) := by
  intro x _
  have hx : s.π (x - ∑ k, s.π x k • s.ℓ k) = 0 := by
    funext j
    simp [map_sub, map_sum, map_smul, s.π_ℓ, Pi.single_apply]
  have hy := s.ker _ hx
  have hxy : x = (x - ∑ k, s.π x k • s.ℓ k) + ∑ k, s.π x k • s.ℓ k := by abel
  rw [hxy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
  · refine Submodule.span_le.mpr ?_ hy
    rintro _ ⟨y, rfl⟩
    rw [u_eq_sum (u := u) (B' := B') b y]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨Fin.castAdd m i, by simp⟩
  · exact Submodule.subset_span ⟨Fin.natAdd a k, by simp⟩

/-- The adapted `B'`-basis `(u ∘ b, ℓ)` of `M`. -/
def basis {a : ℕ} (b : Basis (Fin a) B N) : Basis (Fin (a + m)) B' M :=
  Basis.mk (s.linearIndependent b) (s.span_eq b)

lemma coe_basis {a : ℕ} (b : Basis (Fin a) B N) : ⇑(s.basis b) = Fin.append (u ∘ b) s.ℓ :=
  Basis.coe_mk _ _

lemma basis_castAdd {a : ℕ} (b : Basis (Fin a) B N) (i : Fin a) :
    s.basis b (Fin.castAdd m i) = u (b i) := by
  rw [coe_basis, Fin.append_left]; rfl

lemma basis_natAdd {a : ℕ} (b : Basis (Fin a) B N) (k : Fin m) :
    s.basis b (Fin.natAdd a k) = s.ℓ k := by
  rw [coe_basis, Fin.append_right]

lemma repr_u_castAdd {a : ℕ} (b : Basis (Fin a) B N) (y : N) (i : Fin a) :
    (s.basis b).repr (u y) (Fin.castAdd m i) = algebraMap B B' (b.repr y i) := by
  rw [u_eq_sum (u := u) (B' := B') b y, map_sum]
  simp only [map_smul, ← s.basis_castAdd b, Basis.repr_self, Finsupp.coe_finset_sum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
    Fin.castAdd_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma repr_natAdd {a : ℕ} (b : Basis (Fin a) B N) (x : M) (k : Fin m) :
    (s.basis b).repr x (Fin.natAdd a k) = s.π x k := by
  conv_rhs => rw [← (s.basis b).sum_repr x]
  rw [map_sum, Finset.sum_apply, Fin.sum_univ_add]
  simp only [map_smul, s.basis_castAdd, s.basis_natAdd, s.π_u, s.π_ℓ,
    Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Pi.zero_apply]
  rw [Finset.sum_ite_eq]; simp

lemma repr_u_natAdd {a : ℕ} (b : Basis (Fin a) B N) (y : N) (k : Fin m) :
    (s.basis b).repr (u y) (Fin.natAdd a k) = 0 := by
  rw [repr_natAdd, s.π_u]; rfl

/-- **The block-triangular determinant** under a change of rings. -/
theorem det_append {a : ℕ} (b b' : Basis (Fin a) B N) (ℓ' : Fin m → M) :
    (s.basis b).det (Fin.append (u ∘ b') ℓ') =
      algebraMap B B' (b.det b') * (Matrix.of fun k j => s.π (ℓ' j) k).det := by
  rw [Basis.det_apply, Basis.det_apply,
    ← Matrix.det_reindex_self finSumFinEquiv.symm, RingHom.map_det]
  have : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((s.basis b).toMatrix (Fin.append (u ∘ b') ℓ')) =
      Matrix.fromBlocks ((algebraMap B B').mapMatrix (b.toMatrix b'))
        (Matrix.of fun i j => (s.basis b).repr (ℓ' j) (Fin.castAdd m i)) 0
        (Matrix.of fun k j => s.π (ℓ' j) k) := by
    ext (i | k) (j | j) <;>
      simp [Matrix.reindex_apply, Basis.toMatrix_apply, Fin.append_left, Fin.append_right,
        repr_u_castAdd, repr_natAdd, s.π_u]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

include s in
lemma finrank_eq [Nontrivial B'] {a : ℕ} (b : Basis (Fin a) B N) : finrank B' M = a + m := by
  rw [finrank_eq_card_basis (s.basis b), Fintype.card_fin]

end SplitBC

variable {E F : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
variable {E' F' : Type*} [AddCommGroup E'] [Module B' E'] [AddCommGroup F'] [Module B' F']
  [Module B E'] [IsScalarTower B B' E'] [Module B F'] [IsScalarTower B B' F']

/-- A complement of `(u, v)` over the ring change `B → B'`, compatible with `d : E' → F'`. -/
structure ComplementBC (u : E →ₗ[B] E') (v : F →ₗ[B] F') (d : E' →ₗ[B'] F') (m : ℕ) where
  /-- Splitting on the `E` side. -/
  sE : SplitBC B' u m
  /-- Splitting on the `F` side. -/
  sF : SplitBC B' v m
  ℓ_eq : ∀ j, sF.ℓ j = d (sE.ℓ j)
  π_d : ∀ x, sF.π (d x) = sE.π x

variable [Nontrivial B] [Nontrivial B']

/-- The adapted `B'`-basis, indexed by `Fin (rank)`. -/
def SplitBC.top {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m) (b : Basis (Fin (finrank B N)) B N) :
    Basis (Fin (finrank B' M)) B' M :=
  (s.basis b).reindex (finCongr (s.finrank_eq b).symm)

lemma SplitBC.top_apply {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m)
    (b : Basis (Fin (finrank B N)) B N) (i : Fin (finrank B' M)) :
    s.top b i = Fin.append (u ∘ b) s.ℓ (Fin.cast (s.finrank_eq b) i) := by
  simp only [SplitBC.top, Basis.reindex_apply, finCongr_symm, finCongr_apply, ← SplitBC.coe_basis]

lemma SplitBC.top_castAdd {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m)
    (b : Basis (Fin (finrank B N)) B N) (j : Fin (finrank B N)) :
    s.top b (Fin.cast (s.finrank_eq b).symm (Fin.castAdd m j)) = u (b j) := by
  rw [SplitBC.top_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]; rfl

lemma SplitBC.top_natAdd {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m)
    (b : Basis (Fin (finrank B N)) B N) (k : Fin m) :
    s.top b (Fin.cast (s.finrank_eq b).symm (Fin.natAdd (finrank B N) k)) = s.ℓ k := by
  rw [SplitBC.top_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]

lemma SplitBC.top_det {u : N →ₗ[B] M} {m : ℕ} (s s' : SplitBC B' u m)
    (b b' : Basis (Fin (finrank B N)) B N) :
    (s.top b).det (s'.top b') =
      algebraMap B B' (b.det b') * (Matrix.of fun k j => s.π (s'.ℓ j) k).det := by
  rw [SplitBC.top, Basis.det_reindex]
  have : (⇑(s'.top b') ∘ finCongr (s.finrank_eq b).symm) = Fin.append (u ∘ b') s'.ℓ := by
    funext i
    simp only [SplitBC.top, Function.comp_apply, Basis.reindex_apply, finCongr_symm,
      finCongr_apply, ← SplitBC.coe_basis]
    rfl
  rw [this, SplitBC.det_append]

variable {u : E →ₗ[B] E'} {v : F →ₗ[B] F'} {d : E' →ₗ[B'] F'} {m m' : ℕ}

/-- **Adapted generators transform like generators**, under a change of rings. -/
theorem ComplementBC.gen_top (C : ComplementBC u v d m) (C' : ComplementBC u v d m')
    (eb eb' : Basis (Fin (finrank B E)) B E) (fb fb' : Basis (Fin (finrank B F)) B F) :
    gen (C'.sE.top eb') (C'.sF.top fb') =
      algebraMap B B' (fb.det fb' * eb'.det eb) • gen (C.sE.top eb) (C.sF.top fb) := by
  obtain rfl : m = m' := by
    have h1 := C.sE.finrank_eq eb
    have h2 := C'.sE.finrank_eq eb
    omega
  rw [gen_change (C.sE.top eb) (C'.sE.top eb') (C.sF.top fb) (C'.sF.top fb')]
  congr 1
  set Y := (Matrix.of fun k j => C.sE.π (C'.sE.ℓ j) k).det
  have hE := SplitBC.top_det C.sE C'.sE eb eb'
  have hF := SplitBC.top_det C.sF C'.sF fb fb'
  have hY : (Matrix.of fun k j => C.sF.π (C'.sF.ℓ j) k).det = Y := by
    congr 1; ext k j; simp [C'.ℓ_eq, C.π_d]
  rw [hY] at hF
  rw [hF, map_mul]
  have u1 := Basis_det_mul_det (C.sE.top eb) (C'.sE.top eb')
  have u2 := congrArg (algebraMap B B') (Basis_det_mul_det eb eb')
  rw [map_mul, map_one] at u2
  rw [hE] at u1
  linear_combination (algebraMap B B' (fb.det fb') * algebraMap B B' (eb'.det eb)) * u1 -
    (algebraMap B B' (fb.det fb') * Y * (C'.sE.top eb').det (C.sE.top eb)) * u2

variable [Module.Free B E] [Module.Finite B E] [Module.Free B F] [Module.Finite B F]

/-- `(u, v, d)` admits a complement over `B → B'`. -/
def HasComplementBC (u : E →ₗ[B] E') (v : F →ₗ[B] F') (d : E' →ₗ[B'] F') : Prop :=
  ∃ m, Nonempty (ComplementBC u v d m)

/-- **The comparison map under a change of rings**, semilinear over `B → B'`. -/
def iotaBC (h : HasComplementBC u v d) : DetLine B E F →ₛₗ[algebraMap B B'] DetLine B' E' F' :=
  let C := h.choose_spec.some
  let eb := Module.finBasis B E
  let fb := Module.finBasis B F
  { toFun := fun φ => algebraMap B B' (coeff eb fb φ) •
      (gen (C.sE.top eb) (C.sF.top fb) : DetLine B' E' F')
    map_add' := fun φ ψ => by rw [map_add, map_add, add_smul]
    map_smul' := fun c φ => by
      rw [map_smul, smul_eq_mul, map_mul, mul_smul] }

/-- **`iotaBC` is independent of every choice.** -/
theorem iotaBC_gen (h : HasComplementBC u v d) (C : ComplementBC u v d m)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iotaBC h (gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) := by
  show algebraMap B B' (coeff (Module.finBasis B E) (Module.finBasis B F) (gen eb fb)) •
    (gen (h.choose_spec.some.sE.top (Module.finBasis B E))
      (h.choose_spec.some.sF.top (Module.finBasis B F)) : DetLine B' E' F') = _
  rw [coeff_apply, gen_apply, AlternatingMap.smul_apply, smul_eq_mul,
    ComplementBC.gen_top h.choose_spec.some C (Module.finBasis B E) eb (Module.finBasis B F) fb]

/-- **Base change of determinant lines**: `B' ⊗[B] DetLine E F ≃ DetLine E' F'`. -/
def iotaBCEquiv (h : HasComplementBC u v d) :
    B' ⊗[B] DetLine B E F ≃ₗ[B'] DetLine B' E' F' :=
  ((genBasis (Module.finBasis B E) (Module.finBasis B F)).baseChange B').equiv
    (genBasis (h.choose_spec.some.sE.top (Module.finBasis B E))
      (h.choose_spec.some.sF.top (Module.finBasis B F))) (Equiv.refl _)

theorem iotaBCEquiv_tmul (h : HasComplementBC u v d) (C : ComplementBC u v d m)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iotaBCEquiv h (1 ⊗ₜ gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) := by
  set eb₀ := Module.finBasis B E
  set fb₀ := Module.finBasis B F
  set c := gen eb fb fb₀.det eb₀
  have hgen : gen eb fb = c • gen eb₀ fb₀ := eq_smul_gen eb₀ fb₀ (gen eb fb)
  have h0 : iotaBCEquiv h (1 ⊗ₜ gen eb₀ fb₀) =
      gen (h.choose_spec.some.sE.top eb₀) (h.choose_spec.some.sF.top fb₀) := by
    have := Basis.equiv_apply ((genBasis eb₀ fb₀).baseChange B')
      0 (genBasis (h.choose_spec.some.sE.top eb₀) (h.choose_spec.some.sF.top fb₀)) (Equiv.refl _)
    simpa [Basis.baseChange_apply] using this
  calc iotaBCEquiv h (1 ⊗ₜ gen eb fb)
      = algebraMap B B' c • iotaBCEquiv h (1 ⊗ₜ gen eb₀ fb₀) := by
        rw [hgen, TensorProduct.tmul_smul, ← algebraMap_smul B' c, map_smul]
    _ = algebraMap B B' c • gen (h.choose_spec.some.sE.top eb₀) (h.choose_spec.some.sF.top fb₀) := by
        rw [h0]
    _ = iotaBC h (c • gen eb₀ fb₀) := by
        rw [LinearMap.map_smulₛₗ, iotaBC_gen h h.choose_spec.some]
    _ = gen (C.sE.top eb) (C.sF.top fb) := by rw [← hgen, iotaBC_gen h C]

end ArithCoh.Infrastructure
