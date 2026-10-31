import RequestProject.BaseLinear.SheafAction
import RequestProject.BaseLinear.SchemeActionCore
import RequestProject.Curves.FiniteAffineComparisonCore
import RequestProject.Deligne.TwoChart

/-!
# A06 M2: two-chart `HR` comparison, `R`-linearly

For a scheme `X` with base ring map `φ : R →+* Γ(X, ⊤)`, an `𝒪_X`-module `L`, and two opens
`U ⊔ V = ⊤` with `H¹(U, L) = H¹(V, L) = 0` (e.g. affine and `L` trivial there,
`Curves.affine_vanishing_H1`):

* `twoChartHR1`, `twoChartHR0`: `HR φ L 1 ≃ₗ[R] coker(twoOpenDR)`, `HR φ L 0 ≃ₗ[R] ker(twoOpenDR)`
  (the `R`-linear Mayer–Vietoris equivalences of `BaseLinear/SheafAction`, transported to `⊤`);
* `ChartSections`: `R`-linear identifications of `Γ(U, L)`, `Γ(V, L)`, `Γ(U ⊓ V, L)` with a model
  two-term complex `r0, r1`, compatible with restriction;
* `hr1Equiv`, `hr0Equiv`: `HR φ L 1 ≃ₗ[R] coker(cech2 r0 r1)`, `HR φ L 0 ≃ₗ[R] ker(cech2 r0 r1)`.
-/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.SheafCoh ArithCoh.Curves

namespace ArithCoh.Deligne.A06
universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤)) (L : X.Modules)

/-- Sheaf cohomology on equal opens, `R`-linearly. -/
def RH_congr {q : ℕ} {U W : X.Opens} (h : U = W) :
    RH.{u, u} (baseAction φ L) q U ≃ₗ[R] RH.{u, u} (baseAction φ L) q W := by
  subst h; exact LinearEquiv.refl R _

variable {U V : X.Opens}

/-- **Two-chart `H¹`, `R`-linearly.** -/
def twoChartHR1 (hUV : U ⊔ V = ⊤) (hU : Subsingleton ((modAb L).H' 1 U))
    (hV : Subsingleton ((modAb L).H' 1 V)) :
    HR φ L 1 ≃ₗ[R]
      (RSec (baseAction φ L) (U ⊓ V) ⧸ LinearMap.range (twoOpenDR (baseAction φ L) U V)) :=
  (RH_congr φ L hUV.symm).trans (mayerVietoris_H1_linearEquiv (baseAction φ L) U V hU hV)

/-- **Two-chart `H⁰`, `R`-linearly.** -/
def twoChartHR0 (hUV : U ⊔ V = ⊤) :
    HR φ L 0 ≃ₗ[R] LinearMap.ker (twoOpenDR (baseAction φ L) U V) :=
  (RH_congr φ L hUV.symm).trans (mayerVietoris_H0_linearEquiv (baseAction φ L) U V)

variable (U V)

/-- Section identifications on two charts with a model two-term Čech complex. -/
structure ChartSections {M0 M1 M01 : Type u} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
    (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) where
  a0 : RSec (baseAction φ L) U ≃ₗ[R] M0
  a1 : RSec (baseAction φ L) V ≃ₗ[R] M1
  a01 : RSec (baseAction φ L) (U ⊓ V) ≃ₗ[R] M01
  h0 : ∀ s : (modAb L).val.obj (op U), a01 (sres (modAb L) inf_le_left s) = r0 (a0 s)
  h1 : ∀ s : (modAb L).val.obj (op V), a01 (sres (modAb L) inf_le_right s) = r1 (a1 s)

variable {φ L U V}
variable {M0 M1 M01 : Type u} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
    {r0 : M0 →ₗ[R] M01} {r1 : M1 →ₗ[R] M01}

namespace ChartSections
variable (S : ChartSections φ L U V r0 r1)

lemma a01_twoOpenDR (p : RSec (baseAction φ L) U × RSec (baseAction φ L) V) :
    S.a01 (twoOpenDR (baseAction φ L) U V p) = cech2 r0 r1 (S.a0 p.1, S.a1 p.2) := by
  change S.a01 (twoOpenD (modAb L) U V p) = _
  rw [twoOpenD_apply, map_sub, S.h0, S.h1, cech2_apply]

/-- The pair map `a0 × a1`. -/
def a : (RSec (baseAction φ L) U × RSec (baseAction φ L) V) ≃ₗ[R] M0 × M1 :=
  S.a0.prodCongr S.a1

lemma map_range :
    (LinearMap.range (twoOpenDR (baseAction φ L) U V)).map S.a01.toLinearMap =
      LinearMap.range (cech2 r0 r1) := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨(S.a0 p.1, S.a1 p.2), (S.a01_twoOpenDR p).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨_, ⟨(S.a0.symm m.1, S.a1.symm m.2), rfl⟩, ?_⟩
    rw [S.a01_twoOpenDR]
    simp

lemma map_ker :
    (LinearMap.ker (twoOpenDR (baseAction φ L) U V)).map S.a.toLinearMap =
      LinearMap.ker (cech2 r0 r1) := by
  ext m
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := S.a01_twoOpenDR p
    rw [hp, map_zero] at this
    exact this.symm
  · intro hm
    refine ⟨S.a.symm m, ?_, by simp⟩
    rw [← S.a01.map_eq_zero_iff, S.a01_twoOpenDR]
    rw [← S.a.apply_symm_apply m] at hm
    exact hm

/-- Cokernels agree. -/
def cokerEquiv :
    (RSec (baseAction φ L) (U ⊓ V) ⧸ LinearMap.range (twoOpenDR (baseAction φ L) U V)) ≃ₗ[R]
      (M01 ⧸ LinearMap.range (cech2 r0 r1)) :=
  Submodule.Quotient.equiv _ _ S.a01 S.map_range

/-- Kernels agree. -/
def kerEquiv :
    LinearMap.ker (twoOpenDR (baseAction φ L) U V) ≃ₗ[R] LinearMap.ker (cech2 r0 r1) :=
  S.a.ofSubmodules _ _ S.map_ker

end ChartSections

/-- **`HR(L, 1)` is the model Čech `H¹`.** -/
def hr1Equiv (hUV : U ⊔ V = ⊤) (hU : Subsingleton ((modAb L).H' 1 U))
    (hV : Subsingleton ((modAb L).H' 1 V)) (S : ChartSections φ L U V r0 r1) :
    HR φ L 1 ≃ₗ[R] (M01 ⧸ LinearMap.range (cech2 r0 r1)) :=
  (twoChartHR1 φ L hUV hU hV).trans S.cokerEquiv

/-- **`HR(L, 0)` is the model Čech `H⁰`.** -/
def hr0Equiv (hUV : U ⊔ V = ⊤) (S : ChartSections φ L U V r0 r1) :
    HR φ L 0 ≃ₗ[R] LinearMap.ker (cech2 r0 r1) :=
  (twoChartHR0 φ L hUV).trans S.kerEquiv

end ArithCoh.Deligne.A06
