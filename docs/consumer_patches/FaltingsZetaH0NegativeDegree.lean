import FaltingsZetaCorollary              -- faltingsZetaH0, faltingsZetaDegree, faltingsZeta_primeGenericDegree_nat
import FaltingsArakelovPrincipal          -- RR.arakelovPrincipal_genericDegree (deg_K div f = 0)
import FaltingsCanonicalCartierProof      -- frrCanonical_mem_finset_inf, frrCanonicalRep_divisorSheaf
import FaltingsCanonicalCartierKrullStep  -- frrCanonicalLocalEq, frrCanonicalOrdAt_localEq
import RequestProject.Deligne.FRR.ZChartSections
import RequestProject.Deligne.FRR.ZDivisorVanishing

/-! # Row Z15 (ii)/(iii) on FRR's surface: sections of `RR.divisorSheaf` and `h⁰(D) = 0` for `deg D < 0`

SOURCE ONLY / UNCOMPILED here (FRR's closure of `FaltingsZetaCorollary` is not built on our side). The math
core is compiled: `RequestProject/Deligne/FRR/ZChartSections.lean`, `.../ZDivisorVanishing.lean`
(receipt `RECEIPT_2026-10-31_Z15V_divisor_sections.txt`). FRR names at gifted-allen 1b7722d70.

* `frrZ_ordAt_nonneg_of_stalk`: `ord_q a ≥ 0` for `a ∈ O_{X,q}`.
* `frrZ_divisorCover`: the cover/frames of FRR's own `actualRRDivisorSheaf_principal` proof, for a finite `S`.
* `frrZ_divisorSheaf_H0Equiv`: (iii) `H⁰(X, O(D)) ≃+ L(φ_D) = {f : ∀ x, f·φ_{D,x} ∈ Γ(V_x)}` (FRR's
  `frrCanonicalRep_divisorSheaf` + our `frrZHR0Equiv`), with `frrZ_mem_L_effective`: `f ∈ L(φ_D)`, `f ≠ 0`
  ⇒ `D + div f ≥ 0`.
* `frrZ_divisorSheaf_mul`: (iii) multiplication `H⁰(D) × H⁰(E) → H⁰(D + E)` (on one cover; `φ_{D+E} = φ_D φ_E`).
* **`faltingsZetaH0_eq_zero_of_degree_neg`**: (ii) `deg D < 0 ⇒ h⁰(D) = 0`, FRR's exact `faltingsZetaH0`.
The reverse inclusion `D + div f ≥ 0 ⇒ f ∈ L(φ_D)` is `frrZ_mem_L_of_effective` in
FaltingsZetaDivisorSectionsReverse.lean (normality of the UFD stalks + gluing, compiled core ZNormalSections).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.CanonicalCartier ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Deligne.FRR
open scoped Classical

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `ord_q a ≥ 0` for `a ∈ O_{X,q}` (`frrCanonicalOrdFun_spec` + compiled `frrZ_dvr_exponent_nonneg`). -/
theorem frrZ_ordAt_nonneg_of_stalk (q : RR.Prime C) (a : C.X.functionFieldˣ)
    (r : C.X.presheaf.stalk q.1) (h : (a : C.X.functionField) = algebraMap _ _ r) :
    0 ≤ frrCanonicalOrdAt C hregular q.1 q.2 a := by
  haveI := frrCanonical_stalk_dvr C hregular q.1 q.2
  change 0 ≤ frrCanonicalOrdFun (C.X.presheaf.stalk q.1) a
  obtain ⟨u, hu⟩ := frrCanonicalOrdFun_spec (R := C.X.presheaf.stalk q.1) (K := C.X.functionField) a
  exact frrZ_dvr_exponent_nonneg (frrCanonicalUniformizer_irreducible _) u _ r (h.symm.trans hu)

include hregular hdim in
/-- The cover of FRR's `actualRRDivisorSheaf_principal`: `V x = ⋂_{p ∈ S} W_p(x)`, frames of every `O(−p)`. -/
theorem frrZ_divisorCover (S : Finset (RR.Prime C)) :
    ∃ (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x),
      Nonempty (∀ p ∈ S, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) := by
  have hIp : ∀ (p : RR.Prime C) (x : C.X), ∃ W : C.X.Opens, x ∈ W ∧
      Nonempty (ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W) :=
    fun p => ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
      (RR.primeNegative_locallyRankOne C hregular hdim p)
  choose Wp hxWp hBp using hIp
  exact ⟨fun x => S.inf (fun p => Wp p x),
    fun x => frrCanonical_mem_finset_inf S (fun p => Wp p x) x (fun p _ => hxWp p x),
    ⟨fun p hp x => (hBp p x).some.mono (Finset.inf_le hp)⟩⟩

section Cover
variable {C} {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
include hxV
theorem frrZ_cover_generic (x : C.X) : genericPoint C.X ∈ V x := frrCanonical_generic_mem (hxV x)
theorem frrZ_cover_top : (⨆ x, V x) = ⊤ := eq_top_iff.mpr (fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩)
/-- `ord_q τ_{p,x} = δ_{pq}` for `q ∈ V x` (FRR's `frrCanonicalOrdAt_localEq`). -/
theorem frrZ_ordAt_primeGenOn (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (p : RR.Prime C) (hp : p ∈ S) (q : RR.Prime C) (x : C.X) (hqx : q.1 ∈ V x) :
    frrCanonicalOrdAt C hregular q.1 q.2
        (frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) S B p x) = if p = q then 1 else 0 := by
  have he : frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) S B p x =
      frrCanonicalLocalEq C (frrZ_cover_generic hxV x) S (fun p hp => B p hp x) p := by
    apply Units.ext
    simp only [frrCanonicalPrimeGenOn, frrCanonicalLocalEq, dif_pos hp, frrCanonicalPrimeGen_val, Units.val_mk0]
  rw [he]
  exact frrCanonicalOrdAt_localEq hregular (frrZ_cover_generic hxV x) S _ p hp q hqx

/-- `ord_q φ_{D,x} = D q` for `q ∈ V x`, `φ_{D,x} = ∏_{p ∈ supp D} τ_{p,x}^{D p}`. -/
theorem frrZ_ordAt_phi (d : RR.Prime C →₀ ℤ)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (q : RR.Prime C) (x : C.X) (hqx : q.1 ∈ V x) :
    frrCanonicalOrdAt C hregular q.1 q.2
        (∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) = d q := by
  rw [frrCanonicalOrdAt_prod]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [frrCanonicalOrdAt_zpow, frrZ_ordAt_primeGenOn hregular hxV d.support B p hp q x hqx])]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.mp h).symm
end Cover

/-- **(iii), `H⁰(X, O(D)) ≃+ L(φ_D)`**, on any cover with frames of `O(−p)`, `p ∈ supp D`. -/
def frrZ_divisorSheaf_H0Equiv (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    FaltingsZetaH0Lattice C hregular hdim d ≃+ frrZRatSpace V (frrZ_cover_generic hxV)
      (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) :=
  let h := frrCanonicalRep_divisorSheaf C (frrZ_cover_generic hxV) (frrZ_cover_top hxV) hregular hdim
    (includeFinite (RR.Prime C) (InfinitePlace K) d) B
  frrZHR0Equiv (frrZ_cover_generic hxV) h.choose_spec.1 (baseHom C.f) h.choose_spec.2.some (genericPoint C.X)

/-- **(iii), sections are effective**: `f ∈ L(φ_D)`, `f ≠ 0` ⇒ `D + div f ≥ 0`. -/
theorem frrZ_mem_L_effective (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (f : C.X.functionFieldˣ)
    (hf : (f : C.X.functionField) ∈ frrZRatSpace V (frrZ_cover_generic hxV)
      (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p)) :
    0 ≤ d + RR.actualRRFiniteOrdDivisor C hregular f := by
  intro q
  obtain ⟨t, ht⟩ := hf q.1
  -- `frrZGerm` is `frrCanonicalGermK` by definition
  have ht' := (frrCanonicalGermK_eq_stalk (frrZ_cover_generic hxV q.1) (hxV q.1) t).symm.trans ht
  have h0 := frrZ_ordAt_nonneg_of_stalk C hregular q (f * ∏ p ∈ d.support,
    frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p q.1 ^ d p) _
    (by rw [Units.val_mul]; exact ht'.symm)
  rw [frrCanonicalOrdAt_mul, frrZ_ordAt_phi hregular hxV d B q q.1 (hxV q.1)] at h0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
    RR.actualRRFiniteOrdDivisor_apply]
  linarith

/-- **(iii), multiplication** `H⁰(D) × H⁰(E) → H⁰(D + E)` on a common cover. -/
theorem frrZ_divisorSheaf_mul (d e : RR.Prime C →₀ ℤ) :
    ∃ (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (BD : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
      (BE : ∀ p ∈ e.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
      (BDE : ∀ p ∈ (d + e).support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      ∀ s t, ∃ u, ((frrZ_divisorSheaf_H0Equiv C hregular hdim (d + e) hxV BDE u : _) : C.X.functionField) =
        (frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV BD s : C.X.functionField) *
          (frrZ_divisorSheaf_H0Equiv C hregular hdim e hxV BE t : C.X.functionField) := by
  let S := d.support ∪ e.support
  obtain ⟨V, hxV, ⟨B⟩⟩ := frrZ_divisorCover C hregular hdim S
  have hDS : d.support ⊆ S := Finset.subset_union_left
  have hES : e.support ⊆ S := Finset.subset_union_right
  have hDES : (d + e).support ⊆ S := Finsupp.support_add
  refine ⟨V, hxV, fun p hp => B p (hDS hp), fun p hp => B p (hES hp), fun p hp => B p (hDES hp), fun s t => ?_⟩
  let τ : RR.Prime C → C.X → C.X.functionFieldˣ := fun p x =>
    if hp : p ∈ S then frrCanonicalPrimeGen C (frrZ_cover_generic hxV) p (B p hp) x else 1
  have hτ : ∀ (T : Finset (RR.Prime C)) (hT : T ⊆ S) p (hp : p ∈ T) x,
      frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) T (fun p hp => B p (hT hp)) p x = τ p x :=
    fun T hT p hp x => by simp only [frrCanonicalPrimeGenOn, τ, dif_pos hp, dif_pos (hT hp)]
  have hφ : ∀ (D : RR.Prime C →₀ ℤ) (hT : D.support ⊆ S) x,
      ∏ p ∈ D.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) D.support
        (fun p hp => B p (hT hp)) p x ^ D p = ∏ p ∈ D.support, τ p x ^ D p :=
    fun D hT x => Finset.prod_congr rfl fun p hp => by rw [hτ D.support hT p hp x]
  have hmem := frrZRatSpace_mul V (frrZ_cover_generic hxV)
    (frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV (fun p hp => B p (hDS hp)) s).2
    (frrZ_divisorSheaf_H0Equiv C hregular hdim e hxV (fun p hp => B p (hES hp)) t).2
  have heq : (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support
        (fun p hp => B p (hDS hp)) p x ^ d p) * (fun x => ∏ p ∈ e.support,
        frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) e.support (fun p hp => B p (hES hp)) p x ^ e p) =
      fun x => ∏ p ∈ (d + e).support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) (d + e).support
        (fun p hp => B p (hDES hp)) p x ^ (d + e) p := by
    funext x
    rw [Pi.mul_apply, hφ d hDS x, hφ e hES x, hφ (d + e) hDES x]
    exact (frrZ_prod_zpow_add (fun p => τ p x) d e S hDS hES).symm
  rw [heq] at hmem
  obtain ⟨u, hu⟩ := (frrZ_divisorSheaf_H0Equiv C hregular hdim (d + e) hxV _).surjective ⟨_, hmem⟩
  exact ⟨u, congrArg Subtype.val hu⟩

/-- **(ii), FRR's exact shape: `deg D < 0 ⇒ h⁰(D) = 0`.** A nonzero class gives `f ≠ 0` with
`D + div f ≥ 0` (iii), and `deg (div f) = 0` (`RR.arakelovPrincipal_genericDegree`). -/
theorem faltingsZetaH0_eq_zero_of_degree_neg (d : RR.Prime C →₀ ℤ)
    (hd : faltingsZetaDegree C hregular hdim d < 0) : faltingsZetaH0 C hregular hdim d = 0 := by
  by_contra h0
  haveI hnt : Nontrivial (FaltingsZetaH0Lattice C hregular hdim d) :=
    frrZ_nontrivial_of_finrank_ne_zero K _ h0
  obtain ⟨V, hxV, ⟨B⟩⟩ := frrZ_divisorCover C hregular hdim d.support
  let E := frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV B
  obtain ⟨x, hx⟩ := exists_ne (0 : FaltingsZetaH0Lattice C hregular hdim d)
  have hf0 : (E x : C.X.functionField) ≠ 0 := fun h => hx (E.injective (Subtype.ext (h.trans
    (congrArg Subtype.val (map_zero E)).symm)))
  let f : C.X.functionFieldˣ := Units.mk0 _ hf0
  have hD := frrZ_mem_L_effective C hregular d hxV B f (E x).2
  have hdeg : ∀ p, 0 ≤ RR.primeGenericDegree C hregular hdim p := fun p => by
    obtain ⟨k, hk⟩ := faltingsZeta_primeGenericDegree_nat C hregular hdim p
    rw [hk]; exact Nat.cast_nonneg k
  exact absurd hd (not_lt.mpr (frrZ_finsuppDegree_nonneg _ hdeg d _
    (RR.arakelovPrincipal_genericDegree C hregular hdim f) hD))

end ArithCoh.Faltings.Zeta
