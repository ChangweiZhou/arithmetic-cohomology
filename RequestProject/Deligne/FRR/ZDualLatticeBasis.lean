import RequestProject.Deligne.FRR.ZDualLatticeTrace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-! # Lattice bases and gluing matrices (worker wF1, Z15 `hdual`, input (R2) of the session-12 handoff)

* **`zd_exists_glue`**: `Σ k[x^±]b₀ = Σ k[x^±]b₁` (the sections over `U₀ ∩ U₁`) ⇒ `b₁ = b₀·g` with
  `g, g′ ∈ GL_r(k[x^±])`, `g g′ = g′ g = 1` (`zd_coord_unique`: coordinates over `k[x^±]` are unique).
* **`zd_exists_lattice_basis`**: a finitely generated `S`-lattice `Σ S·aᵢ ⊆ F` (`S` a PID, `E = Frac S`
  through `φ`, e.g. `S = k[x]`, `E = k(x)`) spanning `F` over `E` is `Σ S·bᵢ` for an `E`-basis `b` of `F`
  (`Module.free_of_finite_type_torsion_free'`, `LinearIndependent.iff_fractionRing`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] {r : ℕ}

section Glue
variable {x : Eˣ} (hx : Transcendental k (x : E)) {b0 b1 : Basis (Fin r) E F}

theorem zd_mem_lat_iff {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] E) (a : Fin r → F)
    (m : F) : m ∈ zdLat φ a ↔ ∃ p : Fin r → S, m = ∑ i, φ (p i) • a i :=
  ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

include hx in
/-- Coordinates in `Σ k[x^±]b₀ᵢ` are unique. -/
theorem zd_coord_unique {p q : Fin r → k[T;T⁻¹]}
    (h : ∑ i, zdφ01 k x (p i) • b0 i = ∑ i, zdφ01 k x (q i) • b0 i) : p = q :=
  zdC_injective (zdφ01_injective hx) b0.linearIndependent h

include hx in
/-- **The gluing matrix exists**: if `Σ k[x^±]b₀ = Σ k[x^±]b₁` (both are the sections over
`U₀ ∩ U₁`), then `b₁ = b₀·g` with `g ∈ GL_r(k[x^±])`. -/
theorem zd_exists_glue (h : zdLat (zdφ01 k x) b0 = zdLat (zdφ01 k x) b1) :
    ∃ g g' : Matrix (Fin r) (Fin r) k[T;T⁻¹], g * g' = 1 ∧ g' * g = 1 ∧
      ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i := by
  have h1 : ∀ j, ∃ p : Fin r → k[T;T⁻¹], b1 j = ∑ i, zdφ01 k x (p i) • b0 i := fun j =>
    (zd_mem_lat_iff _ _ _).mp (h ▸ zd_mem_lat _ _ j)
  have h0 : ∀ i, ∃ p : Fin r → k[T;T⁻¹], b0 i = ∑ l, zdφ01 k x (p l) • b1 l := fun i =>
    (zd_mem_lat_iff _ _ _).mp (h.symm ▸ zd_mem_lat _ _ i)
  choose G hG using h1
  choose G' hG' using h0
  let g : Matrix (Fin r) (Fin r) k[T;T⁻¹] := Matrix.of fun i j => G j i
  let g' : Matrix (Fin r) (Fin r) k[T;T⁻¹] := Matrix.of fun l i => G' i l
  have expand : ∀ {c c' : Fin r → F} (M M' : Matrix (Fin r) (Fin r) k[T;T⁻¹])
      (hc : ∀ j, c' j = ∑ i, zdφ01 k x (M i j) • c i) (hc' : ∀ i, c i = ∑ l, zdφ01 k x (M' l i) • c' l)
      (i : Fin r), c i = ∑ m, zdφ01 k x ((M * M') m i) • c m := fun {c c'} M M' hc hc' i => by
    rw [hc' i]
    simp only [hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_comm]
  have one_of : ∀ (c : Basis (Fin r) E F) (M : Matrix (Fin r) (Fin r) k[T;T⁻¹]),
      (∀ i, c i = ∑ m, zdφ01 k x (M m i) • c m) → M = 1 := fun c M hM => by
    ext m i
    have e := zdC_injective (zdφ01_injective hx) c.linearIndependent
      (show zdC (zdφ01 k x) c (fun m => M m i) = zdC (zdφ01 k x) c (Pi.single i 1) by
        rw [zdC_single, zdC_apply]; exact (hM i).symm)
    have := congrFun e m
    simp only [Pi.single_apply] at this
    rw [this, Matrix.one_apply]
  refine ⟨g, g', one_of b0 _ (expand g g' (fun j => hG j) (fun i => hG' i)),
    one_of b1 _ (expand g' g (fun i => hG' i) (fun j => hG j)), fun j => hG j⟩

end Glue

section Basis
variable {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra k S]
  (φ : S →ₐ[k] E) (hφ : Function.Injective φ)
  (hfrac : ∀ e : E, ∃ p q : S, φ q ≠ 0 ∧ e * φ q = φ p)

/-- `S` acting on `F` through `φ : S → E`. -/
abbrev zdAlgS : Algebra S F := ((algebraMap E F).comp φ.toRingHom).toAlgebra

theorem zd_mem_lat_iff_span {n : ℕ} (a : Fin n → F) (m : F) :
    letI := zdAlgS (F := F) φ
    m ∈ zdLat φ a ↔ m ∈ Submodule.span S (Set.range a) := by
  letI := zdAlgS (F := F) φ
  rw [Submodule.mem_span_range_iff_exists_fun, zd_mem_lat_iff]
  have hs : ∀ (c : Fin n → S), ∑ i, c i • a i = ∑ i, φ (c i) • a i := fun c =>
    Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.smul_def]; rfl
  exact ⟨fun ⟨p, hp⟩ => ⟨p, by rw [hs, hp]⟩, fun ⟨c, hc⟩ => ⟨c, by rw [← hs, hc]⟩⟩

include hφ hfrac in
/-- **A finitely generated `S`-lattice spanning `F` over `E` is free on an `E`-basis of `F`**
(`S` a PID with `E = Frac S` through `φ`; e.g. `S = k[x]`, `E = k(x)`). -/
theorem zd_exists_lattice_basis [FiniteDimensional E F] {n : ℕ} (a : Fin n → F)
    (hspan : Submodule.span E (Set.range a) = ⊤) :
    ∃ b : Basis (Fin (finrank E F)) E F, zdLat φ b = zdLat φ a := by
  letI iSE : Algebra S E := φ.toRingHom.toAlgebra
  letI iSF := zdAlgS (F := F) φ
  haveI : IsScalarTower S E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul S E := (faithfulSMul_iff_algebraMap_injective S E).mpr hφ
  haveI : IsFractionRing S E := IsFractionRing.of_field S E fun z => by
    obtain ⟨p, q, hq, h⟩ := hfrac z
    exact ⟨p, q, by rw [eq_div_iff (show algebraMap S E q ≠ 0 from hq)]; exact h⟩
  haveI : Module.IsTorsionFree S F := Module.IsTorsionFree.of_smul_eq_zero fun s m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · left
      have h' : algebraMap E F (φ s) = 0 := h
      exact hφ (((map_eq_zero_iff _ (algebraMap E F).injective).mp h').trans (map_zero φ).symm)
    · exact Or.inr h
  set N := Submodule.span S (Set.range a)
  haveI : Module.Finite S N := Module.Finite.span_of_finite S (Set.finite_range a)
  let c := Module.Free.chooseBasis S N
  let v : Module.Free.ChooseBasisIndex S N → F := fun i => (c i : F)
  have hvN : Submodule.span S (Set.range v) = N := by
    have : v = N.subtype ∘ c := rfl
    rw [this, Set.range_comp, Submodule.span_image, c.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hli : LinearIndependent E v :=
    (LinearIndependent.iff_fractionRing S E).mp (c.linearIndependent.map' N.subtype N.ker_subtype)
  have hsp : ⊤ ≤ Submodule.span E (Set.range v) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hai : a i ∈ Submodule.span S (Set.range v) := by
      rw [hvN]; exact Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.span_le_restrictScalars S E _ hai
  let bE := Basis.mk hli hsp
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex S N) = finrank E F :=
    (Module.finrank_eq_card_basis bE).symm
  refine ⟨bE.reindex (Fintype.equivFinOfCardEq hcard), ?_⟩
  have hr : Submodule.span S (Set.range (bE.reindex (Fintype.equivFinOfCardEq hcard))) = N := by
    rw [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Basis.coe_mk, hvN]
  ext m
  rw [zd_mem_lat_iff_span φ, zd_mem_lat_iff_span φ, hr]

end Basis

end ArithCoh.Deligne.FRR
