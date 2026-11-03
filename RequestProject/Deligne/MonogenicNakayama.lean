import RequestProject.Deligne.ArtinMonogenic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Maps

/-!
# A06 M9: local monogenicity over a local base (Nakayama and the characteristic polynomial)

* `adjoin_eq_top_of_mod`: for `B` finite over a local `T`, a generator mod `𝔪B` generates `B`;
* `cp`, `aeval_cp`, `monoHom`, **`monoEquiv`**: for `B` finite free over `T` and `T[θ] = B`,
  `T[X]/(charpoly θ) ≃ₐ[T] B` (surjective endomorphism of a finite module is injective);
* `finite_quot`: `B/𝔪B` is finite over `k` when `T` has residue field `k`;
* **`exists_gen_loc`**: if moreover `k` is algebraically closed and `LocCyc k B`, then `B = T[θ]`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC

variable {T : Type u} [CommRing T] {B : Type u} [CommRing B] [Algebra T B]

/-- **Nakayama**: a generator of `B/𝔪B` generates `B` (for `B` finite over the local ring `T`). -/
theorem adjoin_eq_top_of_mod [IsLocalRing T] [Module.Finite T B] (θ : B)
    (hθ : ∀ b : B, ∃ s ∈ Algebra.adjoin T {θ},
      b - s ∈ IsLocalRing.maximalIdeal T • (⊤ : Submodule T B)) :
    Algebra.adjoin T {θ} = ⊤ := by
  have hle : (⊤ : Submodule T B) ≤ Subalgebra.toSubmodule (Algebra.adjoin T {θ}) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    intro b _
    obtain ⟨s, hs, hbs⟩ := hθ b
    rw [show b = s + (b - s) by ring]
    exact Submodule.add_mem_sup hs hbs
  exact eq_top_iff.mpr fun b _ => hle Submodule.mem_top

variable (T) [Module.Free T B] [Module.Finite T B]

/-- The characteristic polynomial of multiplication by `θ`. -/
def cp (θ : B) : T[X] := LinearMap.charpoly (Algebra.lmul T B θ)

lemma cp_monic (θ : B) : (cp T θ).Monic := LinearMap.charpoly_monic _

lemma aeval_cp (θ : B) : aeval θ (cp T θ) = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul T B θ)
  rw [Polynomial.aeval_algHom_apply] at h
  have := congrArg (fun φ : Module.End T B => φ 1) h
  simpa using this

/-- The evaluation `T[X]/(charpoly θ) → B`, `X ↦ θ`. -/
def monoHom (θ : B) : AdjoinRoot (cp T θ) →ₐ[T] B :=
  AdjoinRoot.liftAlgHom (cp T θ) (Algebra.ofId T B) θ (by rw [← aeval_cp T θ, Polynomial.aeval_def]; rfl)

lemma monoHom_mk (θ : B) (p : T[X]) : monoHom T θ (AdjoinRoot.mk _ p) = aeval θ p := by
  simp [monoHom, Polynomial.aeval_def]

lemma monoHom_root (θ : B) : monoHom T θ (AdjoinRoot.root _) = θ := by
  simp [monoHom]

/-- **A generator gives `B ≅ T[X]/(charpoly θ)`** (surjective map of free modules of equal rank). -/
def monoEquiv [Nontrivial T] (θ : B) (hθ : Algebra.adjoin T {θ} = ⊤) : AdjoinRoot (cp T θ) ≃ₐ[T] B := by
  have hsurj : Function.Surjective (monoHom T θ) := by
    intro b
    have hb : b ∈ Algebra.adjoin T {θ} := hθ ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨p, rfl⟩ := hb
    exact ⟨AdjoinRoot.mk _ p, monoHom_mk T θ p⟩
  refine AlgEquiv.ofBijective (monoHom T θ) ⟨?_, hsurj⟩
  let pb := AdjoinRoot.powerBasis' (cp_monic T θ)
  have hdim : pb.dim = Module.finrank T B := by
    rw [AdjoinRoot.powerBasis'_dim]; exact LinearMap.charpoly_natDegree _
  let e : AdjoinRoot (cp T θ) ≃ₗ[T] B := pb.basis.equiv (Module.finBasis T B) (finCongr hdim)
  let g : Module.End T (AdjoinRoot (cp T θ)) := e.symm.toLinearMap ∘ₗ (monoHom T θ).toLinearMap
  have hg : Function.Surjective g := e.symm.surjective.comp hsurj
  haveI : Module.Finite T (AdjoinRoot (cp T θ)) := pb.finite
  have hgi := OrzechProperty.injective_of_surjective_endomorphism g hg
  intro a b hab
  exact hgi (by simp [g, hab])

section fibre
variable {k : Type u} [Field k]

/-- **Finiteness of the special fibre** `B/𝔪B` over the residue field `k`. -/
lemma finite_quot {T : Type u} [CommRing T] [IsLocalRing T] [Algebra k T]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField T)))
    {B : Type u} [CommRing B] [Algebra T B] [Algebra k B] [IsScalarTower k T B] [Module.Finite T B] :
    Module.Finite k (B ⧸ Ideal.map (algebraMap T B) (IsLocalRing.maximalIdeal T)) := by
  classical
  set I := Ideal.map (algebraMap T B) (IsLocalRing.maximalIdeal T)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := T) (M := B)
  have key : ∀ b ∈ Submodule.span T (s : Set B),
      Ideal.Quotient.mk I b ∈ Submodule.span k ((s.image (Ideal.Quotient.mk I) : Finset _) : Set (B ⧸ I)) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by simpa using ⟨y, hy, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul t y _ hy =>
      obtain ⟨c, hc⟩ := hres (IsLocalRing.residue T t)
      have : Ideal.Quotient.mk I (t • y) = c • Ideal.Quotient.mk I y := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        congr 1
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply k T B, Ideal.Quotient.eq,
          ← map_sub]
        refine Ideal.mem_map_of_mem _ ?_
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc, sub_eq_zero]; rfl
      rw [this]; exact Submodule.smul_mem _ c hy
  refine ⟨⟨s.image (Ideal.Quotient.mk I), eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact key b (hs ▸ Submodule.mem_top)

/-- **Local monogenicity**: `B` finite over a local `k`-algebra `T` with residue field `k`
(`k` algebraically closed) and `Ω_{B/k}` locally cyclic is generated by one element over `T`. -/
theorem exists_gen_loc [IsAlgClosed k] {T : Type u} [CommRing T] [IsLocalRing T] [Algebra k T]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField T)))
    {B : Type u} [CommRing B] [Algebra T B] [Algebra k B] [IsScalarTower k T B] [Module.Finite T B]
    (hB : LocCyc k B) : ∃ θ : B, Algebra.adjoin T {θ} = ⊤ := by
  set I := Ideal.map (algebraMap T B) (IsLocalRing.maximalIdeal T)
  haveI : Module.Finite k (B ⧸ I) := finite_quot hres
  obtain ⟨θb, hθb⟩ := exists_adjoin_eq_top (hB.of_surjective (B := B ⧸ I) Ideal.Quotient.mk_surjective)
  obtain ⟨θ, rfl⟩ := Ideal.Quotient.mk_surjective θb
  refine ⟨θ, adjoin_eq_top_of_mod θ fun b => ?_⟩
  have hb : Ideal.Quotient.mk I b ∈ Algebra.adjoin k {Ideal.Quotient.mk I θ} := hθb ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨q, hq⟩ := hb
  have hq' : Ideal.Quotient.mk I (aeval θ q) = Ideal.Quotient.mk I b := by
    rw [← hq]
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k I) θ q).symm
  refine ⟨aeval θ q, ?_, ?_⟩
  · rw [← Polynomial.aeval_map_algebraMap T]; exact aeval_mem_adjoin_singleton T θ
  · rw [Ideal.smul_top_eq_map]
    exact Ideal.Quotient.eq.mp hq'.symm

end fibre

end ArithCoh.Deligne.A06.LC
