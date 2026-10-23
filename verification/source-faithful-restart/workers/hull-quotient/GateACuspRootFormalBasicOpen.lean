import GateACuspRootFormalChart
import FormalSchemes.BasicOpenImmersionLRS

/-!
# Gate A3(b): the formal root chart over a basic open is an OPEN piece of the root chart

Let `(R, I)` be an adic ring with `I` finitely generated, `f, θ ∈ R`, `N > 0`, `S = R[t]/(t^N-θ)`
and `R{1/f}` the completed localization (`awayCompletion I f`) with structure map
`j : R → R{1/f}`. The root algebra over the basic open is `T = R{1/f}[t]/(t^N - j θ)`.

Main results:
* `rootAwayEquiv`: a ring isomorphism `T ≃+* S{1/f}` (the completed localization of the root
  algebra at the image of `f`), with `rootAwayEquiv_comp_liftS` (it sends the restriction
  `S → T`, `t ↦ t`, to the structure map `S → S{1/f}`). Constructed from the universal properties
  of `AdjoinRoot`, localization and adic completion (`T` is complete because it is finite free over
  the complete ring `R{1/f}`, `GateACuspRootFormalChart.rootAlg_isAdicComplete`).
* `isOpenImmersion_rootChartAway`: **the restriction morphism of formal root charts
  `Spf T ⟶ Spf S` is an open immersion of locally ringed spaces** — it is the isomorphism
  `Spf T ≅ Spf S{1/f}` followed by the basic open chart of `Spf S` at `f`
  (`FormalSpectrum.isOpenImmersion_basicOpenChart`). Its image is the preimage of `D(f)`.

This is the open-immersion input for gluing formal root charts along basic-open overlaps: the
root chart over a basic open of the base is an open formal subscheme of the root chart.

SCOPE: one basic open of one affine chart. The `FormalScheme.GlueData` of the root cover over the
actual original chain (whose overlaps are the chain's completed Laurent overlap rings) is NOT
assembled here, and nothing identifies the result with EtTh's `R_N`/`Y_N`, the second action,
all-`N` coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open Polynomial AlgebraicGeometry CategoryTheory FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateACuspRootFormalBasicOpen

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart

variable {R : Type u} [CommRing R] (I : Ideal R) (f θ : R) (N : ℕ)

/-- `f` in the root algebra. -/
abbrev fS : RootAlg θ N := algebraMap R (RootAlg θ N) f

/-- The localization `S_f` of the root algebra. -/
abbrev Sf := Localization.Away (fS f θ N)

/-- The ideal `I·S_f` whose completion is `S{1/f}`. -/
abbrev KS : Ideal (Sf f θ N) := (rootIdeal I θ N).map (algebraMap (RootAlg θ N) (Sf f θ N))

/-- The completed localization `S{1/f}` of the root algebra. -/
abbrev Shat := awayCompletion (rootIdeal I θ N) (fS f θ N)

/-- The root algebra over the completed localization: `T = R{1/f}[t]/(t^N - j θ)`. -/
abbrev T := RootAlg (awayCompletionHom I f θ) N

/-- Its ideal of definition. -/
abbrev IT : Ideal (T I f θ N) := rootIdeal (awayCompletionIdeal I f) (awayCompletionHom I f θ) N

/-- The restriction `S → T`, `t ↦ t`. -/
def liftS : RootAlg θ N →+* T I f θ N :=
  baseLift (awayCompletionHom I f) 1 (by rw [one_pow, one_mul])

/-- The structure map `S → S{1/f}`. -/
abbrev awayHomS : RootAlg θ N →+* Shat I f θ N := awayCompletionHom (rootIdeal I θ N) (fS f θ N)

theorem algebraMap_rootAlg (r : R) :
    algebraMap R (RootAlg θ N) r = AdjoinRoot.of _ r := rfl

theorem liftS_of (r : R) :
    liftS I f θ N (AdjoinRoot.of _ r) = AdjoinRoot.of _ (awayCompletionHom I f r) :=
  baseLift_of _ _ _ _

theorem liftS_root : liftS I f θ N (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [liftS, baseLift_root, map_one, one_mul]

theorem liftS_comp_algebraMap :
    (liftS I f θ N).comp (algebraMap R (RootAlg θ N)) =
      (algebraMap (awayCompletion I f) (T I f θ N)).comp (awayCompletionHom I f) := by
  ext r; exact liftS_of I f θ N r

theorem awayCompletionHom_isUnit : IsUnit (awayCompletionHom I f f) := by
  rw [awayCompletionHom, RingHom.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit f).map _

theorem liftS_isUnit : IsUnit (liftS I f θ N (fS f θ N)) := by
  rw [fS, algebraMap_rootAlg, liftS_of]
  exact (awayCompletionHom_isUnit I f).map _

/-- The map `S_f → T`. -/
def ψ : Sf f θ N →+* T I f θ N :=
  IsLocalization.Away.lift (fS f θ N) (liftS_isUnit I f θ N)

theorem ψ_comp : (ψ I f θ N).comp (algebraMap (RootAlg θ N) (Sf f θ N)) = liftS I f θ N :=
  IsLocalization.lift_comp _

theorem KS_map_ψ : (KS I f θ N).map (ψ I f θ N) = IT I f θ N := by
  rw [KS, rootIdeal, Ideal.map_map, Ideal.map_map, ψ_comp, liftS_comp_algebraMap, ← Ideal.map_map,
    map_awayCompletionHom]

theorem hψ (m : ℕ) : KS I f θ N ^ m ≤ (IT I f θ N ^ m).comap (ψ I f θ N) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, KS_map_ψ]

theorem awayMap_comp :
    (Localization.awayMap (algebraMap R (RootAlg θ N)) f).comp
        (algebraMap R (Localization.Away f)) =
      (algebraMap (RootAlg θ N) (Sf f θ N)).comp (algebraMap R (RootAlg θ N)) :=
  IsLocalization.map_comp _

theorem hle_α : (I.map (algebraMap R (Localization.Away f))).map
    (Localization.awayMap (algebraMap R (RootAlg θ N)) f) ≤ KS I f θ N := by
  rw [Ideal.map_map, awayMap_comp, ← Ideal.map_map]

theorem ψ_comp_awayMap :
    (ψ I f θ N).comp (Localization.awayMap (algebraMap R (RootAlg θ N)) f) =
      (algebraMap (awayCompletion I f) (T I f θ N)).comp
        (algebraMap (Localization.Away f) (awayCompletion I f)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  rw [RingHom.comp_assoc, awayMap_comp, ← RingHom.comp_assoc, ψ_comp, liftS_comp_algebraMap,
    RingHom.comp_assoc]
  rfl

variable {I} (hI : I.FG)
include hI

theorem KS_fg : (KS I f θ N).FG := (hI.map _).map _

theorem T_isAdicComplete (hN : 0 < N) : IsAdicComplete (IT I f θ N) (T I f θ N) := by
  haveI : IsAdicComplete (awayCompletionIdeal I f) (awayCompletion I f) :=
    (isAdicRing_awayCompletionIdeal I f hI).toIsAdicComplete
  exact (IsAdicComplete.map_algebraMap_iff (S := T I f θ N) _ (T I f θ N)).mpr
    (rootAlg_isAdicComplete _ _ N hN)

/-- The map `S{1/f} → T`. -/
def Ψ (hN : 0 < N) : Shat I f θ N →+* T I f θ N :=
  haveI := T_isAdicComplete f θ N hI hN
  AdicCompletion.extendRingHom (KS I f θ N) (IT I f θ N) (ψ I f θ N) (hψ I f θ N)

theorem Ψ_of (hN : 0 < N) (b : Sf f θ N) :
    Ψ f θ N hI hN (AdicCompletion.of (KS I f θ N) (Sf f θ N) b) = ψ I f θ N b := by
  haveI := T_isAdicComplete f θ N hI hN
  exact AdicCompletion.extendRingHom_of _ _ _ _ b

theorem Ψ_algebraMap (hN : 0 < N) (b : Sf f θ N) :
    Ψ f θ N hI hN (algebraMap (Sf f θ N) (Shat I f θ N) b) = ψ I f θ N b := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Ψ_of]

theorem Ψ_comp_algebraMap (hN : 0 < N) :
    (Ψ f θ N hI hN).comp (algebraMap (Sf f θ N) (Shat I f θ N)) = ψ I f θ N :=
  RingHom.ext (Ψ_algebraMap f θ N hI hN)

theorem Ψ_comp_awayHomS (hN : 0 < N) :
    (Ψ f θ N hI hN).comp (awayHomS I f θ N) = liftS I f θ N := by
  change (Ψ f θ N hI hN).comp ((algebraMap (Sf f θ N) (Shat I f θ N)).comp
    (algebraMap (RootAlg θ N) (Sf f θ N))) = _
  rw [← RingHom.comp_assoc, Ψ_comp_algebraMap, ψ_comp]

theorem Ψ_continuous (hN : 0 < N) (m : ℕ) (x : Shat I f θ N)
    (hx : x ∈ (KS I f θ N ^ m • ⊤ : Submodule (Sf f θ N) (Shat I f θ N))) :
    Ψ f θ N hI hN x ∈ IT I f θ N ^ m := by
  haveI := T_isAdicComplete f θ N hI hN
  exact AdicCompletion.extendRingHom_continuous _ _ _ _ (KS_fg f θ N hI) m x hx

/-- The map `R{1/f} → S{1/f}` (completion of `R_f → S_f`). -/
def α : awayCompletion I f →+* Shat I f θ N :=
  AdicCompletion.mapCompletion (Localization.awayMap (algebraMap R (RootAlg θ N)) f)
    (hle_α I f θ N) (KS_fg f θ N hI)

theorem α_comp : (α f θ N hI).comp (awayCompletionHom I f) =
    (awayHomS I f θ N).comp (algebraMap R (RootAlg θ N)) := by
  rw [awayCompletionHom, awayHomS, awayCompletionHom, ← RingHom.comp_assoc, α,
    AdicCompletion.mapCompletion_comp_algebraMap, RingHom.comp_assoc, awayMap_comp,
    ← RingHom.comp_assoc]

theorem α_apply (r : R) :
    α f θ N hI (awayCompletionHom I f r) = awayHomS I f θ N (AdjoinRoot.of _ r) :=
  RingHom.congr_fun (α_comp f θ N hI) r

theorem Φ_rel : eval₂ (α f θ N hI) (awayHomS I f θ N (AdjoinRoot.root _))
    (X ^ N - C (awayCompletionHom I f θ)) = 0 := by
  rw [eval₂_root_sub, ← map_pow, root_pow_eq, α_apply, sub_self]

/-- The map `T → S{1/f}`: `R{1/f} → S{1/f}` and `t ↦ t`. -/
def Φ : T I f θ N →+* Shat I f θ N :=
  AdjoinRoot.lift (α f θ N hI) (awayHomS I f θ N (AdjoinRoot.root _)) (Φ_rel f θ N hI)

theorem Φ_of (x : awayCompletion I f) : Φ f θ N hI (AdjoinRoot.of _ x) = α f θ N hI x :=
  AdjoinRoot.lift_of _

theorem Φ_root : Φ f θ N hI (AdjoinRoot.root _) = awayHomS I f θ N (AdjoinRoot.root _) :=
  AdjoinRoot.lift_root _

theorem Φ_comp_algebraMap :
    (Φ f θ N hI).comp (algebraMap (awayCompletion I f) (T I f θ N)) = α f θ N hI :=
  RingHom.ext (Φ_of f θ N hI)

/-- **`Φ` carries the restriction `S → T` to the structure map `S → S{1/f}`.** -/
theorem Φ_comp_liftS : (Φ f θ N hI).comp (liftS I f θ N) = awayHomS I f θ N := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, liftS_of, Φ_of]
    exact α_apply f θ N hI r
  · rw [RingHom.comp_apply, liftS_root, Φ_root]

theorem Φ_map_IT : (IT I f θ N).map (Φ f θ N hI) ≤
    AdicCompletion.idealOfDefinition (KS I f θ N) := by
  have e : ((awayCompletionIdeal I f).map (algebraMap _ (T I f θ N))).map (Φ f θ N hI) =
      (awayCompletionIdeal I f).map (α f θ N hI) := by
    rw [Ideal.map_map (f := algebraMap (awayCompletion I f) (T I f θ N)) (g := Φ f θ N hI),
      Φ_comp_algebraMap]
  exact le_trans (le_of_eq e) (AdicCompletion.idealOfDefinition_map_le _ _ _)

theorem Φ_mem_pow {m : ℕ} {x : T I f θ N} (hx : x ∈ IT I f θ N ^ m) :
    Φ f θ N hI x ∈ AdicCompletion.idealOfDefinition (KS I f θ N) ^ m := by
  have h : Φ f θ N hI x ∈ (IT I f θ N ^ m).map (Φ f θ N hI) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (Φ_map_IT f θ N hI) m h

/-- `Ψ ∘ Φ = id`. -/
theorem Ψ_comp_Φ (hN : 0 < N) : (Ψ f θ N hI hN).comp (Φ f θ N hI) = RingHom.id _ := by
  haveI := T_isAdicComplete f θ N hI hN
  have hK : (I.map (algebraMap R (Localization.Away f))).FG := hI.map _
  apply AdjoinRoot.ringHom_ext
  · refine AdicCompletion.hom_ext_of_continuous _ (IT I f θ N) hK (fun m x hx => ?_)
      (fun m x hx => ?_) (fun b => ?_)
    · simp only [RingHom.comp_apply, Φ_of]
      apply Ψ_continuous
      rw [← AdicCompletion.mem_idealOfDefinition_pow_iff]
      exact AdicCompletion.mapCompletion_mem_pow _ _ _ hK m hx
    · simp only [RingHom.id_comp]
      have hx' := (AdicCompletion.mem_idealOfDefinition_pow_iff m x).mpr hx
      rw [IT, rootIdeal, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx'
    · simp only [RingHom.comp_apply, Φ_of, RingHom.id_apply]
      rw [α, AdicCompletion.mapCompletion_of, Ψ_algebraMap]
      have h := RingHom.congr_fun (ψ_comp_awayMap I f θ N) b
      rw [RingHom.comp_apply, RingHom.comp_apply, AdicCompletion.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply] at h
      exact h
  · rw [RingHom.comp_apply, Φ_root, ← RingHom.comp_apply, Ψ_comp_awayHomS, liftS_root,
      RingHom.id_apply]

/-- `Φ ∘ Ψ = id`. -/
theorem Φ_comp_Ψ (hN : 0 < N) : (Φ f θ N hI).comp (Ψ f θ N hI hN) = RingHom.id _ := by
  haveI : IsAdicComplete (AdicCompletion.idealOfDefinition (KS I f θ N)) (Shat I f θ N) :=
    (AdicCompletion.isAdicRing_map _ (KS_fg f θ N hI)).toIsAdicComplete
  refine AdicCompletion.hom_ext_of_continuous (KS I f θ N)
    (AdicCompletion.idealOfDefinition (KS I f θ N)) (KS_fg f θ N hI) (fun m x hx => ?_)
    (fun m x hx => ?_) (fun b => ?_)
  · rw [RingHom.comp_apply]
    exact Φ_mem_pow f θ N hI (Ψ_continuous f θ N hI hN m x hx)
  · exact (AdicCompletion.mem_idealOfDefinition_pow_iff m x).mpr hx
  · have key : ((Φ f θ N hI).comp (Ψ f θ N hI hN)).comp
        (algebraMap (Sf f θ N) (Shat I f θ N)) = algebraMap (Sf f θ N) (Shat I f θ N) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (fS f θ N))
      simp only [RingHom.comp_assoc]
      rw [show (algebraMap (Sf f θ N) (Shat I f θ N)).comp
          (algebraMap (RootAlg θ N) (Sf f θ N)) = awayHomS I f θ N from rfl,
        Ψ_comp_awayHomS, Φ_comp_liftS]
    have h := RingHom.congr_fun key b
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h

/-- **The root algebra over the completed localization is the completed localization of the
root algebra**: `R{1/f}[t]/(t^N - θ) ≃+* (R[t]/(t^N - θ)){1/f}`. -/
def rootAwayEquiv (hN : 0 < N) : T I f θ N ≃+* Shat I f θ N :=
  RingEquiv.ofRingHom (Φ f θ N hI) (Ψ f θ N hI hN) (Φ_comp_Ψ f θ N hI hN) (Ψ_comp_Φ f θ N hI hN)

theorem rootAwayEquiv_comp_liftS (hN : 0 < N) :
    (rootAwayEquiv f θ N hI hN : T I f θ N →+* Shat I f θ N).comp (liftS I f θ N) =
      awayHomS I f θ N :=
  Φ_comp_liftS f θ N hI

theorem hΦ : IT I f θ N ≤
    (awayCompletionIdeal (rootIdeal I θ N) (fS f θ N)).comap (Φ f θ N hI) :=
  Ideal.map_le_iff_le_comap.mp (Φ_map_IT f θ N hI)

theorem Ψ_map (hN : 0 < N) :
    (awayCompletionIdeal (rootIdeal I θ N) (fS f θ N)).map (Ψ f θ N hI hN) = IT I f θ N := by
  rw [awayCompletionIdeal, AdicCompletion.idealOfDefinition, Ideal.map_map, Ψ_comp_algebraMap,
    KS_map_ψ]

theorem hΨ (hN : 0 < N) :
    awayCompletionIdeal (rootIdeal I θ N) (fS f θ N) ≤ (IT I f θ N).comap (Ψ f θ N hI hN) :=
  Ideal.map_le_iff_le_comap.mp (Ψ_map f θ N hI hN).le

/-- `Spf S{1/f} ⟶ Spf T` induced by `Φ`. -/
abbrev spfΦ := locallyRingedSpaceMap (IT I f θ N)
  (awayCompletionIdeal (rootIdeal I θ N) (fS f θ N)) (Φ f θ N hI) (hΦ f θ N hI)

/-- `Spf T ⟶ Spf S{1/f}` induced by `Ψ`. -/
abbrev spfΨ (hN : 0 < N) := locallyRingedSpaceMap
  (awayCompletionIdeal (rootIdeal I θ N) (fS f θ N)) (IT I f θ N) (Ψ f θ N hI hN) (hΨ f θ N hI hN)

theorem spfΦ_spfΨ (hN : 0 < N) : spfΦ f θ N hI ≫ spfΨ f θ N hI hN = 𝟙 _ := by
  rw [spfΦ, spfΨ, spf_comp_eq, ← locallyRingedSpaceMap_id]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (Φ_comp_Ψ f θ N hI hN)

theorem spfΨ_spfΦ (hN : 0 < N) : spfΨ f θ N hI hN ≫ spfΦ f θ N hI = 𝟙 _ := by
  rw [spfΦ, spfΨ, spf_comp_eq, ← locallyRingedSpaceMap_id]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (Ψ_comp_Φ f θ N hI hN)

/-- **`Spf T ≅ Spf S{1/f}`.** -/
theorem isIso_spfΦ (hN : 0 < N) : IsIso (spfΦ f θ N hI) :=
  ⟨⟨spfΨ f θ N hI hN, spfΦ_spfΨ f θ N hI hN, spfΨ_spfΦ f θ N hI hN⟩⟩

/-- **The root chart over the basic open `D(f)` is an open piece of the root chart**: the
restriction morphism `Spf R{1/f}[t]/(t^N - θ) ⟶ Spf R[t]/(t^N - θ)` (induced by `t ↦ t`) is an
open immersion of locally ringed spaces. -/
theorem isOpenImmersion_rootChartAway (hN : 0 < N) :
    LocallyRingedSpace.IsOpenImmersion
      (formalBaseLift I (awayCompletionIdeal I f) (awayCompletionHom I f)
        (map_awayCompletionHom I f) (1 : awayCompletion I f)
        (by rw [one_pow, one_mul] : awayCompletionHom I f θ = 1 ^ N * awayCompletionHom I f θ)) := by
  haveI := isIso_spfΦ f θ N hI hN
  have hfac : basicOpenChart (rootIdeal I θ N) (fS f θ N) =
      spfΦ f θ N hI ≫ formalBaseLift I (awayCompletionIdeal I f) (awayCompletionHom I f)
        (map_awayCompletionHom I f) (1 : awayCompletion I f)
        (by rw [one_pow, one_mul] :
          awayCompletionHom I f θ = 1 ^ N * awayCompletionHom I f θ) := by
    rw [spfΦ, formalBaseLift, spf_comp_eq, basicOpenChart]
    exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (Φ_comp_liftS f θ N hI).symm
  have h : formalBaseLift I (awayCompletionIdeal I f) (awayCompletionHom I f)
        (map_awayCompletionHom I f) (1 : awayCompletion I f)
        (by rw [one_pow, one_mul] :
          awayCompletionHom I f θ = 1 ^ N * awayCompletionHom I f θ) =
      inv (spfΦ f θ N hI) ≫ basicOpenChart (rootIdeal I θ N) (fS f θ N) := by
    rw [hfac, IsIso.inv_hom_id_assoc]
  rw [h]
  haveI := isOpenImmersion_basicOpenChart (rootIdeal I θ N) (fS f θ N) (hI.map _)
  infer_instance

end Iut.SourceFaithful.GateACuspRootFormalBasicOpen
