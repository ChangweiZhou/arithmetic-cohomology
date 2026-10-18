import ActualGaloisMuFrobenioid
import ActualQMarkingDiagram
import ActualLocalFieldRealization
import ActualLocalMuRealification

/-!
# Actual normalized q-root markings inside the local Galois Frobenioid

Sources: IUT II Definition4.9(i),(iii),(iv),(viii), IUT III
Remark3.9.4(iv). The q root is an actual element of an actual finite field;
its fixing subgroup is an actual open subgroup of G_K. We place the root
in that PREQUOTIENT fixed function group, take its OWN-stage mu quotient,
and retain its actual principal divisor through the source realification.
The normalization N is retained throughout (the source uses N=2*l).

Every actual orbit-base arrow between these root-field orbits preserves
the selected q class after the own-stage mu quotient. This follows from
the actual N-th root equations, rather than an assumed compatibility.
This is local Galois/pilot data, not nonlinear all-integer log-link
synchronization, global cQ3 descent, SHE or Corollary3.12.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualQFrobenioidMarking

open Iut.Frobenioid CategoryTheory
open ActualQMarkingDiagram ActualLocalEmbeddingSystem
open ActualGaloisMuFrobenioid ActualLocalFieldRealization
open ActualLocalRealification ActualLocalMuRealification

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

abbrev NativeB := bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
  (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ

abbrev NativeDiv := divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
  (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ

/-- Actual finite q-root field, represented by its open fixing subgroup. -/
def rootOrbit {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    OrbitObj (PAdicGalois.GK p K) :=
  ⟨X.extension.field.1.fixingSubgroup,
    ActualLocalUnitSystem.stage_fixingSubgroup_open p K X.extension.field⟩

/-- The actual base-field parameter is fixed before quotient at EVERY orbit. -/
def baseFunction (A : OrbitObj (PAdicGalois.GK p K)) (Q : Kˣ) :
    (NativeB (p := p) (K := K)).obj A := by
  let u := Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom Q
  refine ⟨Additive.ofMul u, ord_mem_gammaQ p u, ?_⟩
  intro σ _
  change σ • u = u
  apply Units.ext
  exact σ.commutes (Q : K)

/-- All actual Galois-base pullbacks retain the same base-field parameter. -/
theorem baseFunction_pullback {A A' : OrbitObj (PAdicGalois.GK p K)}
    (f : A ⟶ A') (Q : Kˣ) :
    (NativeB (p := p) (K := K)).pb f (baseFunction A' Q) = baseFunction A Q := by
  apply Subtype.ext
  change (OrbitHom.rep f) • Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom Q =
    Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom Q
  apply Units.ext
  exact (OrbitHom.rep f).commutes (Q : K)

/-- The chosen root in its actual fixed PREQUOTIENT rational-function group. -/
def rootFunction {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    (NativeB (p := p) (K := K)).obj (rootOrbit X) := by
  let u := stageAmbientUnits X.extension X.root
  refine ⟨Additive.ofMul u, ord_mem_gammaQ p u, ?_⟩
  intro σ hσ
  change σ • u = u
  apply Units.ext
  exact (IntermediateField.mem_fixingSubgroup_iff X.extension.field.1 σ).mp hσ
    ((X.root : X.extension.field.1) : PadicAlgCl p) (X.root : X.extension.field.1).property

/-- Normalization is an exact equation in the genuine fixed function group. -/
theorem rootFunction_nsmul {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    N • rootFunction X = baseFunction (rootOrbit X) Q := by
  apply Subtype.ext
  change (stageAmbientUnits X.extension X.root) ^ N =
    Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom Q
  apply Units.ext
  exact ambient_root_equation X.extension N Q X.root X.root_pow

/-- The chosen root class in its OWN fixed-group torsion quotient. -/
def rootMu {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    (actualBMu p K PAdicGalois.gammaQ).obj (rootOrbit X) :=
  muMap (NativeB (p := p) (K := K)) _ (rootFunction X)

/-- All actual orbit-base arrows between actual root-field orbits preserve
the marked q class. Only the prescribed mu ambiguity is removed. -/
theorem rootMu_pullback {N : ℕ} (hN : 0 < N) {Q : Kˣ}
    (X Y : NormalizedRootStage (p := p) N Q) (f : rootOrbit X ⟶ rootOrbit Y) :
    (actualBMu p K PAdicGalois.gammaQ).pb f (rootMu Y) = rootMu X := by
  change (QuotientAddGroup.mk ((NativeB (p := p) (K := K)).pb f (rootFunction Y)) :
    (NativeB (p := p) (K := K)).obj (rootOrbit X) ⧸
      AddCommGroup.torsion ((NativeB (p := p) (K := K)).obj (rootOrbit X))) =
    QuotientAddGroup.mk (rootFunction X)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨N, hN, ?_⟩
  rw [nsmul_sub, ← map_nsmul, rootFunction_nsmul, rootFunction_nsmul,
    baseFunction_pullback, sub_self]

/-- The native marked divisor is computed from the actual root, not chosen
independently as a numerical value. -/
def rootDivisor {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    PAdicGalois.gammaQ := (NativeDiv (p := p) (K := K)).app _ (rootFunction X)

@[simp] theorem rootDivisor_eq_ord {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    (rootDivisor X : ℝ) = PAdicGalois.ord p
      (Additive.ofMul (stageAmbientUnits X.extension X.root)) := rfl

/-- The chosen q-root divisor retains its prescribed N-th root scaling. -/
theorem rootDivisor_nsmul {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    N • rootDivisor X = (NativeDiv (p := p) (K := K)).app _
      (baseFunction (rootOrbit X) Q) := by
  rw [rootDivisor, ← map_nsmul, rootFunction_nsmul]

/-- The fixed base parameter and positive N make the native root divisor
independent of the chosen root field and root. -/
theorem rootDivisor_independent {N : ℕ} (hN : 0 < N) {Q : Kˣ}
    (X Y : NormalizedRootStage (p := p) N Q) : rootDivisor X = rootDivisor Y := by
  apply nsmul_right_injective hN.ne'
  change N • rootDivisor X = N • rootDivisor Y
  rw [rootDivisor_nsmul, rootDivisor_nsmul]
  rfl

/-- The actual native divisor survives the correct objectwise mu quotient. -/
@[simp] theorem rootMu_divisor {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app _ (rootMu X) = rootDivisor X := rfl

/-- The native local pilot object over its actual root-field orbit. -/
def nativePilot {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    PAdicGalois.FrobPf p K := ⟨rootOrbit X, rootDivisor X⟩

/-- The trivial local object at the SAME genuine Galois orbit. -/
def nativeTrivial {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    PAdicGalois.FrobPf p K := ⟨rootOrbit X, 0⟩

/-- The actual q function gives its principal pilot trivialization. -/
def pilotTrivialization {N : ℕ} {Q : Kˣ} (X : NormalizedRootStage (p := p) N Q) :
    nativePilot X ⟶ nativeTrivial X :=
  Model.mk1 (𝟙 _) 0 (gammaCone PAdicGalois.gammaQ).zero_mem (rootFunction X) (by
    change rootDivisor X + 0 = 0 + rootDivisor X
    simp only [add_zero, zero_add])

/-- The root enters the genuine category as a rational function, not a label. -/
@[simp] theorem pilotTrivialization_function {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) : (pilotTrivialization X).u = rootFunction X := rfl

/-- The own-stage mu quotient retains the actual selected pilot function. -/
@[simp] theorem muPilotTrivialization_function {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    ((actualQuotientFunctor p K PAdicGalois.gammaQ).map (pilotTrivialization X)).u =
      rootMu X := rfl

/-- The realified local pilot has the actual native q divisor. -/
@[simp] theorem realifiedPilot_divisor {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    ((((actualRealify p K PAdicGalois.gammaQ).obj (nativePilot X)).α :
      (⊤ : AddSubgroup ℝ)) : ℝ) = rootDivisor X := rfl

/-- The realified principal q function is its actual native divisor. -/
@[simp] theorem realifiedPilotTrivialization_function {N : ℕ} {Q : Kˣ}
    (X : NormalizedRootStage (p := p) N Q) :
    ((((actualRealify p K PAdicGalois.gammaQ).map (pilotTrivialization X)).u :
      (⊤ : AddSubgroup ℝ)) : ℝ) = rootDivisor X := rfl

/-- The root lies in the true maximal ideal when the base Tate parameter
does; the N-th root is not silently replaced by the original parameter. -/
theorem root_norm_lt_one {N : ℕ} {Q : Kˣ} (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) :
    ‖(stageAmbientUnits X.extension X.root : PadicAlgCl p)‖ < 1 :=
  ActualNativeQMonoid.native_root_norm_lt_one p _ K N Q hQ
    (ambient_root_equation X.extension N Q X.root X.root_pow)

/-- The selected q root has a strictly positive native divisor. -/
theorem rootDivisor_pos {N : ℕ} {Q : Kˣ} (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) : 0 < (rootDivisor X : ℝ) := by
  change 0 < -Real.logb (p : ℝ)
    ‖(stageAmbientUnits X.extension X.root : PadicAlgCl p)‖
  exact neg_pos.mpr ((Real.logb_neg_iff (by exact_mod_cast hp.out.one_lt)
    (norm_pos_iff.mpr (stageAmbientUnits X.extension X.root).ne_zero)).mpr
      (root_norm_lt_one hQ X))

/-- The actual q root also gives the native positive degree1 endomorphism. -/
def effectiveQEndomorphism {N : ℕ} {Q : Kˣ} (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) : nativeTrivial X ⟶ nativeTrivial X :=
  Model.mk1 (𝟙 _) (rootDivisor X) (rootDivisor_pos hQ X).le (rootFunction X) (by
    change 0 + rootDivisor X = 0 + rootDivisor X
    rfl)

@[simp] theorem effectiveQEndomorphism_divisor {N : ℕ} {Q : Kˣ}
    (hQ : ‖(Q : K)‖ < 1) (X : NormalizedRootStage (p := p) N Q) :
    (effectiveQEndomorphism hQ X).div = rootDivisor X := rfl

/-- Quotienting changes only the actual rational function's torsion class;
the effective q divisor is literally retained. -/
@[simp] theorem muEffectiveQEndomorphism_divisor {N : ℕ} {Q : Kˣ}
    (hQ : ‖(Q : K)‖ < 1) (X : NormalizedRootStage (p := p) N Q) :
    ((actualQuotientFunctor p K PAdicGalois.gammaQ).map
      (effectiveQEndomorphism hQ X)).div = rootDivisor X := rfl

end Iut.SourceFaithful.ActualQFrobenioidMarking
