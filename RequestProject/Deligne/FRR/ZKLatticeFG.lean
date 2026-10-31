import RequestProject.Deligne.FRR.ZKFieldTower
import RequestProject.Deligne.FRR.ZDualLatticeBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Row Z15 `hdual` (R2): finite generation and spanning of the chart lattices (worker wF1)

Pure algebra over `ZKFieldTower`'s setting (`A ⊆ F` finite over `K[x]`, `F = Frac A`, `x` transcendental,
any tower `K → E → F`):
* **`frrZK_span_eq_top`**: `E·A = F` (`Algebra.adjoin E A` is a field: its generators are algebraic);
* `frrZKAlgF` (`K[X]` on `F` through any `w ∈ E` over `x`, e.g. `w = x` for `zdφ0`, `w = x⁻¹` for `zdφ1`);
* **`frrZK_lattice_fg`**: a `K`-subspace `I ⊆ F` with `x I ⊆ I` and `c I ⊆ A` (`c ≠ 0`) is `zdLat a` for finitely
  many `a` (it embeds in the Noetherian `K[x]`-module `A`);
* `frrZK_lat_le_span`, **`frrZK_lattice_span_top`**: if `E·A = F` and `c' A ⊆ zdLat a` (`c' ≠ 0`), the `a` span `F` over `E`.
On `X_K`: `A = A₀`, `I = I₀ = K·Γ(V₀, O(D))`, `c ∈ Γ(V₀, O(−D))`, `c' ∈ Γ(V₀, O(D))` nonzero.
-/

noncomputable section
set_option autoImplicit false
open Polynomial IntermediateField

namespace ArithCoh.Deligne.FRR

variable {K F : Type} [Field K] [Field F] [Algebra K F] (A : Subalgebra K F) (x : A)
  (hfin : letI := frrZKPolyAlg A x; Module.Finite K[X] A)
  (hfrac : ∀ f : F, ∃ a ∈ A, ∃ b ∈ A, f = a / b)

include hfin hfrac in
/-- **`K(x)·A = K(X)`**: the `K(x)`-span of `A` is all of `F`. -/
theorem frrZK_span_eq_top : Submodule.span K⟮(x : F)⟯ (A : Set F) = ⊤ := by
  have hint : ∀ a ∈ (A : Set F), IsAlgebraic K⟮(x : F)⟯ a := fun a ha =>
    (frrZK_isIntegral_adjoin A x hfin ⟨a, ha⟩).isAlgebraic
  have htop : IntermediateField.adjoin K⟮(x : F)⟯ (A : Set F) = ⊤ := eq_top_iff.mpr fun f _ => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfrac f
    exact div_mem (IntermediateField.subset_adjoin _ _ ha) (IntermediateField.subset_adjoin _ _ hb)
  have h2 := adjoin_toSubalgebra_of_isAlgebraic hint
  rw [htop, IntermediateField.top_toSubalgebra] at h2
  have h3 := congrArg Subalgebra.toSubmodule h2
  rw [Algebra.adjoin_eq_span, Algebra.top_toSubmodule] at h3
  rw [h3]
  congr 1
  exact congrArg (fun S : Submonoid F => (S : Set F)) (Submonoid.closure_eq A.toSubmonoid).symm

variable {E : Type} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F] (w : E)
  (hw : algebraMap E F w = (x : F))

/-- `K[X]` acting on `F` through `w ↦ x` (`zdAlgS (aeval w)`; `w = x` for `zdφ0`, `w = x⁻¹` for `zdφ1`). -/
abbrev frrZKAlgF : Algebra K[X] F := zdAlgS (F := F) (aeval (R := K) w)

include hw in
theorem frrZKAlgF_smul (p : K[X]) (m : F) :
    letI := frrZKAlgF (K := K) (F := F) w
    p • m = aeval (x : F) p * m := by
  letI := frrZKAlgF (K := K) (F := F) w
  rw [Algebra.smul_def]
  congr 1
  change algebraMap E F (aeval w p) = _
  rw [← hw]
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K E F) w p).symm

include hfin hw in
/-- **A `K[x]`-stable `K`-subspace `I ⊆ c⁻¹A` is a finitely generated `K[x]`-lattice** `zdLat a`. -/
theorem frrZK_lattice_fg (I : Submodule K F) (hxI : ∀ m ∈ I, (x : F) * m ∈ I) (c : F) (hc0 : c ≠ 0)
    (hc : ∀ m ∈ I, c * m ∈ A) :
    ∃ (n : ℕ) (a : Fin n → F), zdLat (aeval (R := K) w) a = I := by
  letI := frrZKAlgF (K := K) (F := F) w
  have hpI : ∀ (p : K[X]) (m : F), m ∈ I → aeval (x : F) p * m ∈ I := fun p m hm => by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C, ← Algebra.smul_def]; exact I.smul_mem a hm
    | add p q hp hq => rw [map_add, add_mul]; exact I.add_mem hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_comm _ (x : F), mul_assoc]
      exact hxI _ h
  let I' : Submodule K[X] F :=
    { I.toAddSubmonoid with
      smul_mem' := fun p m hm => by rw [frrZKAlgF_smul A x w hw]; exact hpI p m hm }
  letI := frrZKPolyAlg A x
  let v : A →ₗ[K[X]] F :=
    { toFun := fun a => (a : F)
      map_add' := fun _ _ => rfl
      map_smul' := fun p a => by
        rw [RingHom.id_apply, frrZKAlgF_smul A x w hw, Algebra.smul_def, Subalgebra.coe_mul]
        change ((aeval x p : A) : F) * _ = _
        rw [frrZK_coe_aeval] }
  have hfg : (LinearMap.range v).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := K[X]) (M := A)).map v
  haveI := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : I'.map (LinearMap.mulLeft K[X] c) ≤ LinearMap.range v := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨_, hc m hm⟩, rfl⟩
  have hfgc := isNoetherian_submodule.mp inferInstance _ hle
  have hfgI : I'.FG := by
    have h := hfgc.map (LinearMap.mulLeft K[X] c⁻¹)
    rwa [← Submodule.map_comp, show (LinearMap.mulLeft K[X] c⁻¹).comp
      (LinearMap.mulLeft K[X] c) = LinearMap.id from LinearMap.ext fun m => by
        simp [inv_mul_cancel_left₀ hc0], Submodule.map_id] at h
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfgI
  refine ⟨n, a, Submodule.ext fun m => ?_⟩
  rw [zd_mem_lat_iff_span (aeval (R := K) w) a m, ha]
  rfl


/-- Lattice elements lie in the `E`-span of the generators. -/
theorem frrZK_lat_le_span {S : Type} [CommRing S] [Algebra K S] (ψ : S →ₐ[K] E) {n : ℕ} (a : Fin n → F) :
    (zdLat ψ a : Set F) ⊆ Submodule.span E (Set.range a) := by
  rintro m hm
  obtain ⟨p, rfl⟩ := hm
  rw [zdC_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


/-- **The lattice spans `F` over `E`** as soon as `E·A = F` and `c'·A ⊆ zdLat a` for some `c' ≠ 0`. -/
theorem frrZK_lattice_span_top (hspan : Submodule.span E (A : Set F) = ⊤) {S : Type} [CommRing S]
    [Algebra K S] (ψ : S →ₐ[K] E) {n : ℕ} (a : Fin n → F) (c' : F) (hc'0 : c' ≠ 0)
    (hc' : ∀ b ∈ A, c' * b ∈ zdLat ψ a) : Submodule.span E (Set.range a) = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have hf : c'⁻¹ * f ∈ Submodule.span E (A : Set F) := by rw [hspan]; trivial
  have key : ∀ g ∈ Submodule.span E (A : Set F), c' * g ∈ Submodule.span E (Set.range a) := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem b hb => exact frrZK_lat_le_span ψ a (hc' b hb)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add g g' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul e g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ e h
  have := key _ hf
  rwa [← mul_assoc, mul_inv_cancel₀ hc'0, one_mul] at this

end ArithCoh.Deligne.FRR
