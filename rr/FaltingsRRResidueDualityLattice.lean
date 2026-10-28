import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Finite residue duality, part 5: the lattice (idempotent-ideal) step

Let `A` be a PID with fraction field `K`, `L/K` finite separable, and `B → L` an injective
`A`-algebra map whose image `M = 1 : Submodule B L` is an `A`-lattice.  Write `D = Mᵛ` for the
trace dual.  If

* (easy half) `J · D ⊆ M`, and
* (Noether-different bound) every `y` with `y · D ⊆ M` satisfies `J⁻¹ y ∈ M`,

then `D = J⁻¹ M`, i.e. `c ∈ D ↔ J c ∈ M` (`mem_traceDual_one_iff`).

Proof: `I = J D ⊆ M` satisfies `I ⊆ I²` (by reflexivity of lattices under trace duality and the
Noether bound), hence Nakayama gives `r ≡ 1 (mod I)` with `r I = 0`; `J ∈ I` forces `r = 0`,
so `1 ∈ I`, i.e. `J⁻¹ ∈ D`.
-/

noncomputable section
set_option autoImplicit false
open Module Submodule

namespace ArithCoh.Faltings.ResidueDuality

universe uL

variable {A K B : Type*} {L : Type uL} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Algebra A L] [IsScalarTower A K L] [CommRing B] [Algebra A B] [Algebra B L]
  [IsScalarTower A B L]

local notation:max I:max "ᵛ" => Submodule.traceDual A K I

/-- A lattice `N` (as a `B`-submodule of `L`) is spanned over `A` by a `K`-basis of `L`. -/
theorem exists_basis_of_isLattice [IsPrincipalIdealRing A] (N : Submodule B L)
    [h : IsLattice K (N.restrictScalars A)] :
    ∃ (κ : Type uL) (_ : Fintype κ) (_ : DecidableEq κ) (b : Basis κ K L),
      N.restrictScalars A = span A (Set.range b) := by
  classical
  let bN := Module.Free.chooseBasis A (N.restrictScalars A)
  refine ⟨_, inferInstance, inferInstance, bN.extendOfIsLattice K, ?_⟩
  have hr : Set.range (bN.extendOfIsLattice K) =
      (N.restrictScalars A).subtype '' Set.range bN := by
    rw [← Set.range_comp]
    ext x; simp
  rw [hr, ← Submodule.map_span, bN.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Lattices are reflexive for the trace duality. -/
theorem traceDual_traceDual_of_isLattice [IsPrincipalIdealRing A] (N : Submodule B L)
    [IsLattice K (N.restrictScalars A)] : Nᵛᵛ = N := by
  classical
  obtain ⟨κ, _, _, b, hb⟩ := exists_basis_of_isLattice (A := A) (K := K) N
  have h1 := traceDual_span_of_basis A N b hb
  have h2 := traceDual_span_of_basis A (Nᵛ) b.traceDual h1
  rw [Basis.traceDual_traceDual, ← hb] at h2
  exact Submodule.restrictScalars_injective A _ _ h2

/-- **Lattice step of finite residue duality.** -/
theorem mem_traceDual_one_iff [IsPrincipalIdealRing A]
    (hinj : Function.Injective (algebraMap B L))
    [hM : IsLattice K ((1 : Submodule B L).restrictScalars A)]
    (J : L) (hJ : J ≠ 0) (h1 : (1 : L) ∈ (1 : Submodule B L)ᵛ)
    (hE : ∀ c ∈ (1 : Submodule B L)ᵛ, J * c ∈ (1 : Submodule B L))
    (hH : ∀ y : L, (∀ c ∈ (1 : Submodule B L)ᵛ, y * c ∈ (1 : Submodule B L)) →
      J⁻¹ * y ∈ (1 : Submodule B L))
    (c : L) : c ∈ (1 : Submodule B L)ᵛ ↔ J * c ∈ (1 : Submodule B L) := by
  classical
  set M : Submodule B L := 1 with hMdef
  set D : Submodule B L := Mᵛ with hDdef
  have hMref : Dᵛ = M := traceDual_traceDual_of_isLattice M
  have hMD : M ≤ D := by
    intro m hm
    obtain ⟨β, rfl⟩ := (Submodule.mem_one).mp hm
    have : algebraMap B L β = β • (1 : L) := by rw [Algebra.smul_def, mul_one]
    rw [this]; exact D.smul_mem β h1
  let I : Submodule B L := span B {J} * D
  have hIM : I ≤ M := by
    rw [Submodule.mul_le]
    intro a ha z hz
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ k (hE z hz)
  have hJI : J ∈ I := Submodule.mem_span_singleton_mul.mpr ⟨1, h1, mul_one J⟩
  -- finiteness
  have hMfg : (M.restrictScalars A).FG := hM.fg
  have hIfgA : (I.restrictScalars A).FG := hMfg.of_le (by
    intro z hz; exact hIM hz)
  have hDfg : (D.restrictScalars A).FG := by
    obtain ⟨κ, _, _, b, hb⟩ := exists_basis_of_isLattice (A := A) (K := K) M
    rw [hDdef, traceDual_span_of_basis A M b hb]
    exact Submodule.fg_span (Set.finite_range _)
  let N : Submodule B L := I * D
  have hNfg : (N.restrictScalars A).FG := by
    rw [Submodule.restrictScalars_mul]; exact hIfgA.mul hDfg
  have hNspan : span K (N.restrictScalars A : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : J⁻¹ * x ∈ span K ((M.restrictScalars A : Submodule A L) : Set L) := by
      rw [hM.span_eq_top]; trivial
    have key : ∀ z ∈ span K ((M.restrictScalars A : Submodule A L) : Set L),
        J * z ∈ span K (N.restrictScalars A : Set L) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        refine Submodule.subset_span ?_
        change J * z ∈ N
        have : J * z = (J * 1) * z := by ring
        rw [this]
        exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self J) h1)
          (hMD hz)
      | zero => rw [mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul k a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ k ha
    have := key _ hx
    rwa [← mul_assoc, mul_inv_cancel₀ hJ, one_mul] at this
  haveI : IsLattice K (N.restrictScalars A) := ⟨hNfg, hNspan⟩
  have hNref : Nᵛᵛ = N := traceDual_traceDual_of_isLattice N
  -- `Nᵛ ⊆ M`
  have hNM : Nᵛ ≤ M := by
    intro y hy
    have hyJ : ∀ c ∈ D, (y * J) * c ∈ M := by
      intro c hc
      rw [← hMref]
      intro d hd
      have hmem : J * c * d ∈ N := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_mul.mpr ⟨c, hc, rfl⟩) hd
      have := hy _ hmem
      rw [Algebra.traceForm_apply] at this ⊢
      rwa [show y * J * c * d = y * (J * c * d) by ring]
    have := hH _ hyJ
    rwa [mul_comm y J, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul] at this
  have hDN : D ≤ N := by
    have : D ≤ Nᵛᵛ := le_traceDual_comm.mpr (hMref ▸ hNM)
    rwa [hNref] at this
  have hII : I ≤ I * I := by
    have : I ≤ span B {J} * N := mul_le_mul_left' hDN (span B {J})
    calc I ≤ span B {J} * N := this
      _ = I * I := mul_left_comm _ _ _
  -- Nakayama
  let 𝔦 : Ideal B := I.comap (Algebra.linearMap B L)
  have hle : I ≤ 𝔦 • I := by
    refine hII.trans ?_
    rw [Submodule.mul_le]
    intro a ha b hb
    obtain ⟨β, hβ⟩ := (Submodule.mem_one).mp (hIM ha)
    have hβ𝔦 : β ∈ 𝔦 := by
      change algebraMap B L β ∈ I
      rw [hβ]; exact ha
    rw [← hβ, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul hβ𝔦 hb
  obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔦 I
    (Submodule.FG.of_restrictScalars A hIfgA) hle
  have hr : r = 0 := by
    have := hr0 J hJI
    rw [Algebra.smul_def, mul_eq_zero] at this
    rcases this with h | h
    · exact hinj (by rw [h, map_zero])
    · exact absurd h hJ
  rw [hr, zero_sub, neg_mem_iff] at hr1
  have h1I : (1 : L) ∈ I := by
    have : algebraMap B L 1 ∈ I := hr1
    rwa [map_one] at this
  obtain ⟨c₀, hc₀, hJc₀⟩ := Submodule.mem_span_singleton_mul.mp h1I
  have hinv : J⁻¹ ∈ D := by
    have : c₀ = J⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hJc₀
    rw [← this]; exact hc₀
  constructor
  · exact hE c
  · intro hc
    obtain ⟨β, hβ⟩ := (Submodule.mem_one).mp hc
    have : c = β • J⁻¹ := by
      rw [Algebra.smul_def, hβ, mul_comm J c, mul_assoc, mul_inv_cancel₀ hJ, mul_one]
    rw [this]; exact D.smul_mem β hinv

end ArithCoh.Faltings.ResidueDuality
