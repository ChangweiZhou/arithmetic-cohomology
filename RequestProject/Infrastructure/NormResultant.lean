import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The norm in `R[X]/(h)` is the resultant

General infrastructure. For a commutative nontrivial ring `R`, a monic `h ∈ R[X]` of degree `m`
and `q ∈ R[X]` with `deg q ≤ n`:

  **`norm_mk_eq_resultant`**: `Nm_{(R[X]/h)/R}(q mod h) = Res(h, q)` (Mathlib's
  `Polynomial.resultant h q m n`, the determinant of the Sylvester matrix).

Proof. The Sylvester map `(p, r) ↦ h r + q p` on `R[X]_m × R[X]_n` factors as `T ∘ E` with
* `T (a, b) = a + h b`, whose matrix is upper unitriangular (`h` monic), so `det T = 1`;
* `E (p, r) = ((qp) mod h, r + (qp) div h)`, block lower triangular with the identity on
  `0 × R[X]_n`; on the quotient it is multiplication by `q` on `R[X]_m ≅ R[X]/(h)`.
-/

noncomputable section

open Polynomial Module

namespace ArithCoh.Infrastructure

variable {R : Type*} [CommRing R] [Nontrivial R] {h : R[X]} (hm : h.Monic) (q : R[X])
  {n : ℕ} (hq : q.natDegree ≤ n)

local notation "m" => h.natDegree

include hm in
lemma degree_lt_of_mem {a : R[X]} (ha : a ∈ R[X]_m) : a.degree < h.degree := by
  rw [mem_degreeLT] at ha
  rwa [degree_eq_natDegree hm.ne_zero]

include hm in
lemma mk_modByMonic' (P : R[X]) : AdjoinRoot.mk h (P %ₘ h) = AdjoinRoot.mk h P := by
  rw [AdjoinRoot.mk_eq_mk]
  exact Dvd.intro (-(P /ₘ h)) (by linear_combination -(modByMonic_add_div P hm))

include hm in
lemma modByMonic_mem (P : R[X]) : P %ₘ h ∈ R[X]_m := by
  rw [mem_degreeLT, ← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm

/-- `T (a, b) = a + h b`. -/
def tMap (n : ℕ) : R[X]_(h.natDegree) × R[X]_n →ₗ[R] R[X]_(h.natDegree + n) where
  toFun ab := ⟨ab.1 + h * ab.2, by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ab
    rw [mem_degreeLT] at ha hb ⊢
    refine (degree_add_le _ _).trans_lt (max_lt (ha.trans_le (by exact_mod_cast le_self_add)) ?_)
    rw [mul_comm, hm.degree_mul, degree_eq_natDegree hm.ne_zero, add_comm, Nat.cast_add]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot hb⟩
  map_add' x y := by ext1; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
  map_smul' c x := by ext1; simp [smul_add]

lemma tMap_apply (ab : R[X]_m × R[X]_n) :
    (tMap hm n ab : R[X]) = (ab.1 : R[X]) + h * (ab.2 : R[X]) := rfl

lemma tMap_bijective : Function.Bijective (tMap hm n) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ e
    have e' : a + h * b = a' + h * b' := congrArg Subtype.val e
    have u := div_modByMonic_unique (f := a + h * b) b a hm ⟨rfl, degree_lt_of_mem hm ha⟩
    have u' := div_modByMonic_unique (f := a + h * b) b' a' hm ⟨e'.symm, degree_lt_of_mem hm ha'⟩
    have h1 : a = a' := u.2.symm.trans u'.2
    have h2 : b = b' := u.1.symm.trans u'.1
    subst h1 h2; rfl
  · rintro ⟨P, hP⟩
    refine ⟨(⟨P %ₘ h, modByMonic_mem hm P⟩, ⟨P /ₘ h, ?_⟩), ?_⟩
    · rw [mem_degreeLT] at hP ⊢
      by_cases h0 : P /ₘ h = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      have hge := (divByMonic_eq_zero_iff hm).not.mp h0
      rw [not_lt, degree_eq_natDegree hm.ne_zero] at hge
      have : P ≠ 0 := by rintro rfl; simp at h0
      rw [degree_eq_natDegree this, Nat.cast_le] at hge
      rw [degree_eq_natDegree h0, Nat.cast_lt, natDegree_divByMonic _ hm]
      rw [degree_eq_natDegree this, Nat.cast_lt] at hP
      omega
    · ext1; exact modByMonic_add_div P hm

/-- `T` as an isomorphism. -/
def tEquiv : (R[X]_m × R[X]_n) ≃ₗ[R] R[X]_(m + n) := LinearEquiv.ofBijective _ (tMap_bijective hm)

/-- The basis of `R[X]_m × R[X]_n` used by Mathlib's Sylvester matrix. -/
abbrev bProd (h : R[X]) (n : ℕ) : Basis (Fin (h.natDegree + n)) R (R[X]_(h.natDegree) × R[X]_n) :=
  ((degreeLT.basis R h.natDegree).prod (degreeLT.basis R n)).reindex finSumFinEquiv

omit [Nontrivial R] in
lemma bProd_castAdd (i : Fin m) : bProd h n (Fin.castAdd n i) = (degreeLT.basis R m i, 0) := by
  simp [bProd]

omit [Nontrivial R] in
lemma bProd_natAdd (j : Fin n) : bProd h n (Fin.natAdd m j) = (0, degreeLT.basis R n j) := by
  simp [bProd]

/-- **`det T = 1`**: its matrix is upper unitriangular. -/
lemma det_tMap :
    (LinearMap.toMatrix (bProd h n) (degreeLT.basis R (m + n)) (tMap hm n)).det = 1 := by
  have entry : ∀ k c, LinearMap.toMatrix (bProd h n) (degreeLT.basis R (m + n)) (tMap hm n) k c =
      ((tMap hm n (bProd h n c) : R[X])).coeff k := fun k c => by
    rw [LinearMap.toMatrix_apply, degreeLT.basis_repr]
  have hc : ∀ c : Fin (m + n), (tMap hm n (bProd h n c) : R[X]) =
      Fin.addCases (fun i : Fin m => (X ^ (i : ℕ) : R[X])) (fun j : Fin n => h * X ^ (j : ℕ)) c := by
    intro c
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · rw [bProd_castAdd, Fin.addCases_left, tMap_apply]
      simp only [degreeLT.basis_val, Submodule.coe_zero, mul_zero, add_zero]
    · rw [bProd_natAdd, Fin.addCases_right, tMap_apply]
      simp only [degreeLT.basis_val, Submodule.coe_zero, zero_add]
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun c _ => ?_
    rw [entry, hc]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · simp
    · simp only [Fin.addCases_right, Fin.val_natAdd]
      rw [coeff_mul_X_pow, hm.coeff_natDegree]
  · intro k c hck
    have hck' : (c : ℕ) < k := Fin.lt_def.mp hck
    rw [entry, hc]
    revert hck'
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · intro hck'
      simp only [Fin.addCases_left]
      rw [coeff_X_pow, if_neg]
      intro e; simp at hck'; omega
    · intro hck'
      simp only [Fin.addCases_right]
      simp only [Fin.val_natAdd] at hck'
      apply coeff_eq_zero_of_natDegree_lt
      calc (h * X ^ (j : ℕ)).natDegree ≤ h.natDegree + (j : ℕ) :=
            natDegree_mul_le.trans (by rw [natDegree_X_pow])
        _ < k := hck'

/-- `E = T⁻¹ ∘ Syl`. -/
def eMap : (R[X]_m × R[X]_n) →ₗ[R] (R[X]_m × R[X]_n) :=
  (tEquiv (n := n) hm).symm.toLinearMap ∘ₗ sylvesterMap h q le_rfl hq

lemma t_eMap (x : R[X]_m × R[X]_n) :
    tMap hm n (eMap hm q hq x) = sylvesterMap h q le_rfl hq x := by
  change tEquiv hm ((tEquiv hm).symm _) = _
  rw [LinearEquiv.apply_symm_apply]

lemma eMap_inr (r : R[X]_n) : eMap hm q hq (0, r) = (0, r) := by
  apply (tEquiv (n := n) hm).injective
  change tMap hm n _ = tMap hm n _
  rw [t_eMap]
  ext1
  rw [tMap_apply, sylvesterMap_apply_coe]
  simp

lemma eMap_fst (p : R[X]_m) (r : R[X]_n) :
    ((eMap hm q hq (p, r)).1 : R[X]) = (q * (p : R[X])) %ₘ h := by
  set e := eMap hm q hq (p, r)
  have h1 := congrArg Subtype.val (t_eMap hm q hq (p, r))
  rw [tMap_apply, sylvesterMap_apply_coe] at h1
  have u := div_modByMonic_unique (f := h * (r : R[X]) + q * (p : R[X])) (e.2 : R[X]) (e.1 : R[X])
    hm ⟨h1, degree_lt_of_mem hm e.1.2⟩
  have hz : (h * (r : R[X])) %ₘ h = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hm]; exact dvd_mul_right _ _
  rw [← u.2, add_modByMonic, hz, zero_add]

/-- Multiplication by `q` on `R[X]_m ≅ R[X]/(h)`. -/
def mulMod : R[X]_m →ₗ[R] R[X]_m :=
  LinearMap.codRestrict (R[X]_m) ((modByMonicHom h) ∘ₗ LinearMap.mulLeft R q ∘ₗ (R[X]_m).subtype)
    (fun p => modByMonic_mem hm _)

lemma mulMod_apply (p : R[X]_m) : (mulMod hm q p : R[X]) = (q * (p : R[X])) %ₘ h := rfl

/-- `R[X]_m ≃ R[X]/(h)`. -/
def quotEquiv : R[X]_m ≃ₗ[R] AdjoinRoot h :=
  LinearEquiv.ofBijective ((AdjoinRoot.mkₐ h).toLinearMap ∘ₗ (R[X]_m).subtype) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨p, hp⟩ e
      change AdjoinRoot.mk h p = 0 at e
      rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hm,
        (modByMonic_eq_self_iff hm).mpr (degree_lt_of_mem hm hp)] at e
      ext1; exact e
    · intro x
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      exact ⟨⟨P %ₘ h, modByMonic_mem hm P⟩, mk_modByMonic' hm P⟩)

lemma quotEquiv_apply (p : R[X]_m) : quotEquiv hm p = AdjoinRoot.mk h (p : R[X]) := rfl

lemma det_mulMod :
    haveI : Module.Free R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
    haveI : Module.Finite R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
    LinearMap.det (mulMod hm q) = Algebra.norm R (AdjoinRoot.mk h q) := by
  haveI : Module.Free R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
  haveI : Module.Finite R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
  rw [Algebra.norm_apply, ← LinearMap.det_conj (mulMod hm q) (quotEquiv hm)]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, rfl⟩ := (quotEquiv hm).surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, quotEquiv_apply, quotEquiv_apply, mulMod_apply,
    mk_modByMonic' hm, map_mul]
  rfl

/-- `det E = det (q · on R[X]/(h))`. -/
lemma det_eMap : LinearMap.det (eMap hm q hq) = LinearMap.det (mulMod hm q) := by
  set V := R[X]_m × R[X]_n
  set Wsub : Submodule R V := LinearMap.range (LinearMap.inr R (R[X]_m) (R[X]_n))
  let eW : R[X]_n ≃ₗ[R] Wsub := LinearEquiv.ofInjective _ LinearMap.inr_injective
  let eQ : (V ⧸ Wsub) ≃ₗ[R] R[X]_m :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.ker_fst R (R[X]_m) (R[X]_n)).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ LinearMap.fst_surjective)
  haveI : Module.Free R Wsub := .of_equiv eW
  haveI : Module.Finite R Wsub := .equiv eW
  haveI : Module.Free R (V ⧸ Wsub) := .of_equiv eQ.symm
  have he : Wsub ≤ Wsub.comap (eMap hm q hq) := by
    rintro _ ⟨r, rfl⟩
    exact ⟨r, by rw [LinearMap.inr_apply, eMap_inr]⟩
  rw [LinearMap.det_eq_det_mul_det Wsub _ he]
  have h1 : LinearMap.restrict (eMap hm q hq) he = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨_, ⟨r, rfl⟩⟩ := x
    apply Subtype.ext
    rw [LinearMap.restrict_apply, LinearMap.id_apply]
    change eMap hm q hq (0, r) = (0, r)
    exact eMap_inr hm q hq r
  have h2 : Wsub.mapQ Wsub (eMap hm q hq) he =
      eQ.symm.toLinearMap ∘ₗ mulMod hm q ∘ₗ eQ.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨p, r⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply eQ.injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Submodule.mapQ_apply]
    have hq' : ∀ y : V, eQ (Submodule.Quotient.mk y) = y.1 := fun _ => rfl
    rw [hq', hq']
    apply Subtype.ext
    rw [eMap_fst, mulMod_apply]
  rw [h1, h2, LinearMap.det_id, one_mul]
  have := LinearMap.det_conj (mulMod hm q) eQ.symm
  rwa [LinearEquiv.symm_symm] at this

include hm hq in
/-- **The norm is the resultant.** For monic `h` of degree `m` and `deg q ≤ n`,
`Nm_{(R[X]/h)/R}(q) = Res(h, q)` (Mathlib's Sylvester-matrix resultant). -/
theorem norm_mk_eq_resultant :
    haveI : Module.Free R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
    haveI : Module.Finite R (AdjoinRoot h) := .of_basis (AdjoinRoot.powerBasis' hm).basis
    Algebra.norm R (AdjoinRoot.mk h q) = resultant h q h.natDegree n := by
  rw [← det_mulMod hm q, ← det_eMap hm q hq, resultant, ← toMatrix_sylvesterMap' h q le_rfl hq]
  have hs : sylvesterMap h q le_rfl hq = tMap hm n ∘ₗ eMap hm q hq := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, t_eMap]
  rw [hs, LinearMap.toMatrix_comp _ (bProd h n), Matrix.det_mul, det_tMap, one_mul,
    LinearMap.det_toMatrix]

end ArithCoh.Infrastructure
