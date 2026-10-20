import ActualOriginalThetaConstantCoverPath

/-!
# Applying the existing genuine Galois comparison through its native char0 chart

Only the actual original comparison is used. These lemmas expose its already
constructed action on cover fibers and then on native constant elements.
No arithmetic section square or constant-action hypothesis is introduced.
-/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
attribute [local instance low] Classical.propDecidable
noncomputable section
set_option linter.style.setOption false
set_option maxHeartbeats 1000000
-- Await kernel checking before subsequent declaration checkpoints.
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverComparison
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverFibres ActualOriginalThetaConstantCoverPath


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"imports_and_setup\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

section Transport
variable {k O : Type u} [Field k] [Field O] [Algebra k O]
variable {F F' : IntermediateField k O} (h : F = F') [IsGalois F O] [IsGalois F' O]
variable {H : Subgroup (O ≃ₐ[F] O)} {S : Set (O ≃ₐ[F] O)}
variable (hH : IsClosed (H : Set (O ≃ₐ[F] O)))
variable {H' : Subgroup (O ≃ₐ[F'] O)} {S' : Set (O ≃ₐ[F'] O)}
variable (hH' : IsClosed (H' : Set (O ≃ₐ[F'] O)))
variable (hHH : ∀ s, s ∈ H ↔ Genuine.galEquivOfEq h s ∈ H')
variable (hSS : ∀ s, s ∈ S ↔ Genuine.galEquivOfEq h s ∈ S')

/-- The actual equal-subfield comparison preserves the same quotient representative. -/
theorem transport_mk (s : H) :
    Genuine.pi1EquivOfEq h hH hH' hHH hSS (QuotientGroup.mk s) =
      QuotientGroup.mk (⟨Genuine.galEquivOfEq h s.val,(hHH s.val).mp s.property⟩ : H') := by
  subst h
  have e : ∀ s, Genuine.galEquivOfEq (rfl : F = F) s = s := fun s =>
    AlgEquiv.ext fun x => Genuine.galEquivOfEq_apply rfl s x
  have hHe : H = H' := Subgroup.ext (by simpa only [e] using hHH)
  have hSe : S = S' := Set.ext (by simpa only [e] using hSS)
  subst hHe
  subst hSe
  have hs : (⟨Genuine.galEquivOfEq (rfl : F = F) s.val, (hHH s.val).mp s.property⟩ : H) = s :=
    Subtype.ext (e s.val)
  calc
    _ = QuotientGroup.mk s := by with_unfolding_all rfl
    _ = _ := congrArg QuotientGroup.mk hs.symm

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"transport_mk\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- A cast of the reflexive quotient equivalence along an equality of the
actual defining sets preserves each original quotient representative. -/
theorem cast_refl_mk {S0 S1 : Set (O ≃ₐ[F] O)} (he : S1 = S0)
    (hc : (GaloisPi1.pi1 H S0 hH ≃ₜ* GaloisPi1.pi1 H S0 hH) =
      (GaloisPi1.pi1 H S0 hH ≃ₜ* GaloisPi1.pi1 H S1 hH)) (s : H) :
    (cast hc (ContinuousMulEquiv.refl (GaloisPi1.pi1 H S0 hH)))
      (QuotientGroup.mk s) = QuotientGroup.mk s := by
  subst S1
  rfl

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"cast_refl_mk\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

end Transport

section GenuineChart
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic]
variable (n : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

/-- Same prequotient function automorphism, at the actual k(x)-Galois chart. -/
def galoisLift (s : Genuine.Hgp E n M pm) : (Genuine.galoisData E n M pm).H :=
  ⟨Genuine.galEquiv E s.val,(Genuine.mem_galoisData_H E s.val).mpr s.property⟩


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"galoisLift\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

theorem galoisLift_value (s : Genuine.Hgp E n M pm) (x : Genuine.Ω E) :
    (galoisLift E n M pm s).val x = s.val x := Genuine.galEquiv_apply E s.val x


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"galoisLift_value\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- Native pi1Of field transport keeps exactly the original quotient representative. -/
theorem pi1Equiv_mk (s : Genuine.Hgp E n M pm) :
    Genuine.pi1Equiv E n M pm (QuotientGroup.mk s) =
      QuotientGroup.mk (galoisLift E n M pm s) := by
  exact transport_mk (Genuine.hbase E) _ _ _ _ s


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"pi1Equiv_mk\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The characteristic-zero presentation changes no original quotient element. -/
theorem pi1EquivC_mk (s : Genuine.Hgp E n M pm) :
    Genuine.pi1EquivC E n M pm (QuotientGroup.mk s) = QuotientGroup.mk s := by
  exact Genuine.pi1EquivC_mk E n M pm s


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"pi1EquivC_mk\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- Direct application of the source's genuine etale/Galois equivalence. -/
theorem etaleEquiv_inverse_mk (s : Genuine.Hgp E n M pm) :
    (Genuine.etaleEquiv E n M pm).symm (QuotientGroup.mk s) =
      (Genuine.galoisData E n M pm).equivPi1.symm
        (QuotientGroup.mk (galoisLift E n M pm s)) := by
  change (Genuine.galoisData E n M pm).equivPi1.symm
    (Genuine.pi1Equiv E n M pm (QuotientGroup.mk s)) = _
  rw [pi1Equiv_mk]


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"etaleEquiv_inverse_mk\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The actual comparison acts on EVERY genuine cover fiber by the existing
semilinear Galois action; this is not a new compatibility input. -/
theorem etaleEquiv_inverse_mk_app (s : Genuine.Hgp E n M pm)
    (X : EquivEtale (Genuine.galoisData E n M pm).R (Genuine.galoisData E n M pm).A)
    (t : X.B →ₐ[(Genuine.galoisData E n M pm).R] Genuine.Ω E) :
    ((Genuine.etaleEquiv E n M pm).symm (QuotientGroup.mk s)).app X t =
      (Genuine.galoisData E n M pm).fibreSmul (galoisLift E n M pm s) X t := by
  rw [etaleEquiv_inverse_mk]
  exact (Genuine.galoisData E n M pm).equivPi1_symm_mk_app _ X t

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"etaleEquiv_inverse_mk_app\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- On a genuinely constant cover element, the source semilinear action is
ordinary postcomposition by the SAME original function automorphism. -/
theorem etaleEquiv_inverse_mk_fixed (s : Genuine.Hgp E n M pm)
    (X : EquivEtale (Genuine.galoisData E n M pm).R (Genuine.galoisData E n M pm).A)
    (t : X.B →ₐ[(Genuine.galoisData E n M pm).R] Genuine.Ω E) (b : X.B)
    (hb : ∀ a, (X.act a).σ b = b) :
    (show X.B →ₐ[(Genuine.galoisData E n M pm).R] Genuine.Ω E from
      ((Genuine.etaleEquiv E n M pm).symm (QuotientGroup.mk s)).app X t) b =
      s.val (t b) := by
  rw [etaleEquiv_inverse_mk_app]
  rw [(Genuine.galoisData E n M pm).fibreSmul_apply, hb]
  exact galoisLift_value E n M pm s (t b)

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"etaleEquiv_inverse_mk_fixed\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

end GenuineChart

section Presentation
variable {k : Type u} [Field k] [CharZero k] (C : Orbicurve k)

/-- The closure identification of the ACTUAL characteristic-zero presentation. -/
def presentationOmega : C.temperedPresentation.1.Ω ≃ₐ[k] Genuine.Ω C.E := by
  rw [Orbicurve.temperedPresentation_of_charZero]
  exact AlgEquiv.refl


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"presentationOmega\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- Equality elimination for the exact dependent presentation/closure pair. -/
theorem pair_cast {P : Type*} {T : P → Type*} {x y : P} (h : x = y)
    (hc : T y = T x) (t : T y) :
    (⟨x, cast hc t⟩ : Sigma T) = ⟨y, t⟩ := by
  subst y
  rfl


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"pair_cast\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The native closure chart retains the SAME dependent original presentation. -/
theorem presentation_pair :
    (⟨C.temperedPresentation, presentationOmega C⟩ :
      Σ P : Σ Y : TemperedFundamentalGroups.AffineOrbifold k,
        {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi},
        P.1.Ω ≃ₐ[k] Genuine.Ω C.E) =
      ⟨⟨Genuine.orbifold C.E C.level C.M C.pm,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).toMonoidHom,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).continuous⟩, AlgEquiv.refl⟩ := by
  unfold presentationOmega
  exact pair_cast (Orbicurve.temperedPresentation_of_charZero C) _ _


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"presentation_pair\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The actual fixed-cover action proposition, packaged solely to eliminate
all dependent cover/category/closure transports in ONE original chart equality. -/
def FixedAt (g : Genuine.Hgp C.E C.level C.M C.pm)
    (S : Σ P : Σ Y : TemperedFundamentalGroups.AffineOrbifold k,
      {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi},
      P.1.Ω ≃ₐ[k] Genuine.Ω C.E) : Prop :=
  ∀ (f : S.1.1.etalePi1), S.1.2.1 f = QuotientGroup.mk g →
    ∀ (X : EquivEtale S.1.1.R S.1.1.A)
      (t : X.B →ₐ[S.1.1.R] S.1.1.Ω) (b : X.B),
      (∀ a, (X.act a).σ b = b) →
      S.2 ((show X.B →ₐ[_] _ from f.app X t) b) = g.val (S.2 (t b))


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"FixedAt\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The source native char0 chart computes the actual constant action. -/
theorem presentation_fixed (g : Genuine.Hgp C.E C.level C.M C.pm)
    (f : C.temperedPresentation.1.etalePi1)
    (h : C.temperedPresentation.2.1 f = (QuotientGroup.mk g : C.genuinePi1))
    (X : EquivEtale C.temperedPresentation.1.R C.temperedPresentation.1.A)
    (t : X.B →ₐ[C.temperedPresentation.1.R] C.temperedPresentation.1.Ω) (b : X.B)
    (hb : ∀ a, (X.act a).σ b = b) :
    presentationOmega C ((show X.B →ₐ[_] _ from f.app X t) b) =
      g.val (presentationOmega C (t b)) := by
  revert f h X t b hb
  change FixedAt C g ⟨C.temperedPresentation, presentationOmega C⟩
  rw [presentation_pair]
  intro f h X t b hb
  have hf : f = (Genuine.etaleEquiv C.E C.level C.M C.pm).symm
      (QuotientGroup.mk g) := by
    apply ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
      (Genuine.pi1EquivC C.E C.level C.M C.pm)).injective
    exact h.trans (by rw [ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.apply_symm_apply, pi1EquivC_mk])
  rw [hf]
  exact etaleEquiv_inverse_mk_fixed _ _ _ _ g X t b hb

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"presentation_fixed\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

end Presentation

section NativeChart
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (w : Index h27 D)

/-- The original native chart is exactly this presentation's closure identification. -/
theorem nativeOmega_eq_presentation : nativeOmegaEquiv h27 D w =
    presentationOmega (localCurve h27 D w) := by
  let C := localCurve h27 D w
  have hn : (⟨C.temperedPresentation, nativeOmegaEquiv h27 D w⟩ :
      Σ P : Σ Y : TemperedFundamentalGroups.AffineOrbifold (K h27 D w),
        {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi},
        P.1.Ω ≃ₐ[K h27 D w] Genuine.Ω C.E) =
      ⟨⟨Genuine.orbifold C.E C.level C.M C.pm,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).toMonoidHom,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).continuous⟩, AlgEquiv.refl⟩ := by
    unfold nativeOmegaEquiv
    exact pair_cast (Orbicurve.temperedPresentation_of_charZero C) _ _
  exact sigma_mk_injective
    (β := fun P : (Σ Y : TemperedFundamentalGroups.AffineOrbifold (K h27 D w),
      {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi}) =>
        P.1.Ω ≃ₐ[K h27 D w] Genuine.Ω C.E)
    (i := C.temperedPresentation) (hn.trans (presentation_pair C).symm)


run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"nativeOmega_eq_presentation\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

/-- The actual native comparison computes the action on any fixed cover
coefficient, using precisely the same characteristic-zero presentation. -/
theorem nativeComparison_fixed (g : CurveGalois h27 D w)
    (f : FibreAut (genericFibre h27 D w))
    (h : nativeComparison h27 D w f = curveQuotient h27 D w g)
    (X : Covers h27 D w) (t : (genericFibre h27 D w).obj X) (b : X.B)
    (hb : ∀ a, (X.act a).σ b = b) :
    nativeOmegaEquiv h27 D w (genericValue h27 D w X (f.app X t) b) =
      curveAction h27 D w g (nativeOmegaEquiv h27 D w (genericValue h27 D w X t b)) := by
  let C := localCurve h27 D w
  have hn : (⟨C.temperedPresentation, nativeOmegaEquiv h27 D w⟩ :
      Σ P : Σ Y : TemperedFundamentalGroups.AffineOrbifold (K h27 D w),
        {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi},
        P.1.Ω ≃ₐ[K h27 D w] Genuine.Ω C.E) =
      ⟨⟨Genuine.orbifold C.E C.level C.M C.pm,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).toMonoidHom,
        ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
          (Genuine.pi1EquivC C.E C.level C.M C.pm)).continuous⟩, AlgEquiv.refl⟩ := by
    unfold nativeOmegaEquiv
    exact pair_cast (Orbicurve.temperedPresentation_of_charZero C) _ _
  revert f h X t b hb
  change FixedAt C g ⟨C.temperedPresentation, nativeOmegaEquiv h27 D w⟩
  rw [hn]
  intro f h X t b hb
  have hf : f = (Genuine.etaleEquiv C.E C.level C.M C.pm).symm
      (QuotientGroup.mk g) := by
    apply ((Genuine.etaleEquiv C.E C.level C.M C.pm).trans
      (Genuine.pi1EquivC C.E C.level C.M C.pm)).injective
    exact h.trans (by rw [ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.apply_symm_apply, pi1EquivC_mk])
  rw [hf]
  exact etaleEquiv_inverse_mk_fixed _ _ _ _ g X t b hb

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-kernel-stage.json" "{\"after_declaration_command\": \"nativeComparison_fixed\", \"Elab.async\": false, \"proof_pass_requires_zero_diagnostics\": true}")

end NativeChart

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverComparison

#check @Iut.SourceFaithful.ActualOriginalThetaConstantCoverComparison.nativeComparison_fixed
