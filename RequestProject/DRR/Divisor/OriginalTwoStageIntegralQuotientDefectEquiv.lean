module

public import RequestProject.DRR.Divisor.OriginalTwoStageStrictTotalQuotient

/-!
# R27: the ORIGINAL geometric/split total quotient comparison is an O_K-automorphism

R27 strictified the genuine finite staged-to-direct comparison over
the original double-Cartier kernel, without changing any original
nonacyclic S6 differential. The resulting strict total projection
factors as
       q_strict = theta ∘ q_split
and is homotopic over O_K to the original geometric total quotient
projection q_geo.

A priori theta was merely an endomorphism. Here we prove it is a
TRUE INTEGRAL AUTOMORPHISM, not just an isomorphism after tensoring
with the fraction field. The proof does NOT assume it is identity.

The critical elementary input is a two-term rigidity lemma:
if a quasi-isomorphism of two-term complexes is bijective in
degree ONE, then it is bijective in degree ZERO. The proof uses
the FULL integral H0 kernel and H1 cokernel, including torsion:
- H0 injectivity proves injectivity in degree zero;
- H1 injectivity gives lifting of the target differential
  image through the source differential, and H0 surjectivity
  removes the remaining cycle.

For the strict R27 staged/direct finite-projective comparison
the degree-one map is literally IDENTITY because the old source
kernel inclusions are identity in degree one and their strict
square commutes. Thus the degree-zero map is an integral
bijective O_K-linear map.

The R26 finite exact total quotient row has an integral section.
The strict comparison preserves its TRUE kernel injection and
maps it to the direct model's literal kernel inclusion.
A bijective map respecting these two kernels gives a bijection
between their original quotient modules. We prove this directly,
not by assuming abstract determinant classes agree.

Consequently theta is an O_K-linear equivalence, and the
geometric projection is integrally HOMOTOPIC to a genuine
automorphic change of the R26 chosen-split projection.
This closes the old "do these projections define the same
total quotient up to integral coordinates?" problem, but NOT
whether theta has unit determinant ONE relative to the
original supported filtration; its graded quotient-factor
Koszul permutation and two-order DRR insertion equality
remain open.

No Lean compilation, CI or executed axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}

/-- Integral two-term rigidity: a genuine H0/H1 quasi-isomorphism
whose map in degree one is BIJECTIVE also has a bijective degree-zero
map. Neither H1 vanishing nor finite freeness is used. -/
theorem TwoTermHom.bijective_f0_of_quasiIso_and_bijective_f1
    (f : TwoTermHom dA dB)
    (hf : IsQuasiIso f)
    (h1 : Function.Bijective f.f1) :
    Function.Bijective f.f0 := by
  constructor
  · intro x y hxy
    have hzero : f.f0 (x-y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hd : dA (x-y) = 0 := by
      apply h1.1
      rw [f.comm_apply, hzero, map_zero, map_zero]
    let z : TwoTermH0 dA := ⟨x-y, by
      change dA (x-y) = 0
      exact hd⟩
    have hz : f.H0map z = 0 := by
      apply Subtype.ext
      exact hzero
    have hz0 : z = 0 := hf.1.1 (by
      simpa only [map_zero] using hz)
    have hsub : x-y = 0 := congrArg Subtype.val hz0
    exact sub_eq_zero.mp hsub
  · intro y
    obtain ⟨b, hb⟩ := h1.2 (dB y)
    have hq : f.H1map (Submodule.Quotient.mk b :
        TwoTermH1 dA) = 0 := by
      rw [TwoTermHom.H1map_mk]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨y, hb.symm⟩
    have hz : (Submodule.Quotient.mk b : TwoTermH1 dA) = 0 :=
      hf.2.1 (by simpa only [map_zero] using hq)
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have hdy : dB (y - f.f0 x) = 0 := by
      rw [map_sub, ← f.comm_apply, hx, hb, sub_self]
    let z : TwoTermH0 dB := ⟨y-f.f0 x, by
      change dB (y-f.f0 x) = 0
      exact hdy⟩
    obtain ⟨w, hw⟩ := hf.1.2 z
    have hcomp : f.f0 w.1 = y-f.f0 x :=
      congrArg Subtype.val hw
    refine ⟨x+w.1, ?_⟩
    rw [map_add, hcomp]
    abel

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The R27 STRICT staged-to-direct S6 comparison is the identity
on the shared original degree-one kernel-model carrier.
This follows from its ACTUAL strict square and the fact that
both genuine original double-kernel injections have degree-one
identity in their finite extension constructions. -/
theorem originalTwoStageToTotalStrictFiniteComparison_f1_id
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN).f1 =
      LinearMap.id := by
  have h := originalTwoStageToTotalStrictFiniteComparison_kernelSquare
    C E F N hN
  have hh := congrArg (fun v : TwoTermHom
    (originalTwoStageKernelFiniteModel C E F N hN).d
    (originalTotalDirectAmbientFiniteModel C E F N hN).d => v.f1) h
  change
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN).f1 ∘ₗ
      LinearMap.id = LinearMap.id at hh
  simpa only [LinearMap.comp_id] using hh

/-- The correct original homotopy-strict finite S6 comparison
is a bijection in DEGREE ZERO, not only a quasi-isomorphism.
This is an integral statement: the entire possible H1 torsion
was used to establish surjectivity. -/
theorem originalTwoStageToTotalStrictFiniteComparison_f0_bijective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Function.Bijective
      (originalTwoStageToTotalStrictFiniteComparison C E F N hN).f0 :=
  TwoTermHom.bijective_f0_of_quasiIso_and_bijective_f1
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN)
    (originalTwoStageToTotalStrictFiniteComparison_isQuasiIso
      C E F N hN)
    (by
      rw [originalTwoStageToTotalStrictFiniteComparison_f1_id]
      exact Function.bijective_id)

/-- The forced original geometric total quotient defect theta
is INJECTIVE over O_K. Its proof uses actual original kernel
exactness and the strict comparison's integral degree-zero
injectivity. In particular no torsion is discarded by
extension of scalars. -/
theorem originalTwoStageTotalQuotientDefect_injective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Function.Injective
      (originalTwoStageTotalQuotientDefect C E F N hN) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  let row := originalFiniteStageTotalRow0 C E F N hN
  let σ := row.chooseSection
  let u := originalTwoStageToTotalStrictFiniteComparison C E F N hN
  let q := originalTwoStageStrictTotalProjection C E F N hN
  have hu := (originalTwoStageToTotalStrictFiniteComparison_f0_bijective
    C E F N hN).1
  have hker := originalTwoStageToTotalStrictFiniteComparison_kernelSquare
    C E F N hN
  intro x y hxy
  have h0 : q.f0 (σ.1 (x-y)) = 0 := by
    change
      (originalTwoStageTotalQuotientDefect C E F N hN) (x-y) = 0
    rw [map_sub, hxy, sub_self]
  let t := u.f0 (σ.1 (x-y))
  have ht : t.2 = 0 := h0
  have htr : t = ((t.1,0) :
      (originalTotalDirectAmbientFiniteModel C E F N hN).P0) :=
    Prod.ext rfl ht
  have hright : u.f0 (row.i t.1) = t := by
    have hh := congrArg (fun v : TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTotalDirectAmbientFiniteModel C E F N hN).d => v.f0 t.1) hker
    change u.f0 (row.i t.1) =
      (originalTotalDirectFiniteInjection C E F N hN).f0 t.1 at hh
    simpa only [htr] using hh
  have hsource : σ.1 (x-y) = row.i t.1 := by
    apply hu
    exact hright.symm
  have hq := LinearMap.congr_fun σ.2 (x-y)
  change row.q (σ.1 (x-y)) = x-y at hq
  rw [hsource] at hq
  have hz : row.q (row.i t.1) = 0 := row.exact.apply_apply_eq_zero _
  rw [hz] at hq
  exact sub_eq_zero.mp hq.symm

/-- The forced original geometric total quotient defect theta
is SURJECTIVE over O_K because the staged-to-direct map is
a bijection on finite degree zero and the direct total-quotient
finiteProjection is literally a product projection. -/
theorem originalTwoStageTotalQuotientDefect_surjective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Function.Surjective
      (originalTwoStageTotalQuotientDefect C E F N hN) := by
  have hsurj := (originalTwoStageToTotalStrictFiniteComparison_f0_bijective
    C E F N hN).2
  intro q
  obtain ⟨t, ht⟩ := hsurj
    ((0,q) : (originalTotalDirectAmbientFiniteModel C E F N hN).P0)
  let T := originalTwoStageAmbientFiniteModel C E F N hN
  let row := originalFiniteStageTotalRow0 C E F N hN
  refine ⟨row.q t, ?_⟩
  have hfactor := LinearMap.congr_fun
    (originalTwoStageStrictTotalProjection_factor C E F N hN) t
  change
    (originalTwoStageStrictTotalProjection C E F N hN).f0 t =
      (originalTwoStageTotalQuotientDefect C E F N hN)
        (row.q t) at hfactor
  rw [← hfactor]
  change
    (originalDirectFiniteTotalQuotientProjection C E F N hN).f0
      ((originalTwoStageToTotalStrictFiniteComparison C E F N hN).f0 t) = q
  rw [ht]
  rfl

/-- The discrepancy between the chosen original R26 splitting
and the independent genuine R25 geometric total quotient
projection is a TRUE INTEGRAL LINEAR AUTOMORPHISM of the
original total supported H0 module—not a rational scalar
or an arbitrary Picard-class identification. -/
def originalTwoStageTotalQuotientDefectEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) ≃ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) :=
  LinearEquiv.ofBijective
    (originalTwoStageTotalQuotientDefect C E F N hN)
    ⟨originalTwoStageTotalQuotientDefect_injective C E F N hN,
     originalTwoStageTotalQuotientDefect_surjective C E F N hN⟩

end ArithCoh.DRR.Divisor
