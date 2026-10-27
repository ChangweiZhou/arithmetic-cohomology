import Iut.SourceFaithful.Algebra.RootLocalizationKernel
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Gate A, kernel K2 (continued): completed basic-open maps

Self-contained Lean 4.28 / Mathlib replacement kernel.  It does **not** use the local
formal-spectrum library (`FormalSpectrum.*`); it formalizes the purely algebraic part of the
completed-overlap restriction naturality argument:

* `levelMap`, `completionMap`: the completed map `AdicCompletion I R →+* AdicCompletion J S`
  of a ring map `ψ` with `I.map ψ ≤ J`, its value on every level and on constants;
* `completion_ringHom_ext_succ`: joint injectivity of the positive-level evaluations;
* `eq_completionMap_of_levels`: the reassembly principle -- a ring map into the completion
  whose positive levels factor through *some* level maps agreeing with `ψ` on base elements
  is the completed map (no commuting square is assumed for the completed maps);
* `locMap`, `map_locIdeal_le`, `locIdeal_fg`: the actual localization lift and the *derived*
  ideal bound and finite generation for localized ideals of definition;
* the K2 specialization: equality of root basic opens from the unit `T`, the comparison
  `S[(b xi1)⁻¹] ≃ S[(f xi0)⁻¹] = L`, the derived ideal bounds of `fOpen`, `bOpen`, and the
  equality of the completed signed coordinates in the completion of `L` at the extended ideal.
-/

noncomputable section

namespace GateAKernels.Task2

open IsLocalization

/-! ## Generic completed maps -/

section Completion

variable {R S : Type*} [CommRing R] [CommRing S]

theorem pow_le_comap_pow {I : Ideal R} {J : Ideal S} {ψ : R →+* S} (h : I.map ψ ≤ J) (n : ℕ) :
    I ^ n ≤ (J ^ n).comap ψ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono h n

/-- Level-`n` map `R ⧸ I ^ n →+* S ⧸ J ^ n` induced by `ψ`. -/
noncomputable def levelMap (I : Ideal R) (J : Ideal S) (ψ : R →+* S) (h : I.map ψ ≤ J) (n : ℕ) :
    R ⧸ I ^ n →+* S ⧸ J ^ n :=
  Ideal.quotientMap (J ^ n) ψ (pow_le_comap_pow h n)

variable (I : Ideal R) (J : Ideal S) (ψ : R →+* S) (h : I.map ψ ≤ J)

@[simp] theorem levelMap_mk (n : ℕ) (r : R) :
    levelMap I J ψ h n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (ψ r) :=
  Ideal.quotientMap_mk

theorem factorPow_comp_levelMap {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (levelMap I J ψ h n) =
      (levelMap I J ψ h m).comp (Ideal.Quotient.factorPow I hle) := by
  apply Ideal.Quotient.ringHom_ext
  ext r
  simp [Ideal.Quotient.factorPow]

theorem factorPow_evalₐ {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hle s

theorem completionMap_compatible {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp
        ((levelMap I J ψ h n).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (levelMap I J ψ h m).comp (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  simp only [RingHom.comp_apply]
  rw [← RingHom.comp_apply (Ideal.Quotient.factorPow J hle), factorPow_comp_levelMap,
    RingHom.comp_apply]
  simp [factorPow_evalₐ]

/-- The completed map `AdicCompletion I R →+* AdicCompletion J S` of `ψ`
(the analogue of `AdicCompletion.mapCompletion ψ h hJ`). -/
noncomputable def completionMap : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun n => (levelMap I J ψ h n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (completionMap_compatible I J ψ h)

@[simp] theorem evalₐ_completionMap (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (completionMap I J ψ h x) =
      levelMap I J ψ h n (AdicCompletion.evalₐ I n x) := by
  exact AdicCompletion.evalₐ_liftRingHom J _ (completionMap_compatible I J ψ h) n x

@[simp] theorem completionMap_of (r : R) :
    completionMap I J ψ h (AdicCompletion.of I R r) = AdicCompletion.of J S (ψ r) :=
  AdicCompletion.ext_evalₐ fun n => by simp

/-- Joint injectivity of the positive-level evaluations, for ring maps into a completion. -/
theorem completion_ringHom_ext_succ {X : Type*} [CommRing X] {F G : X →+* AdicCompletion J S}
    (H : ∀ n x, AdicCompletion.evalₐ J (n + 1) (F x) = AdicCompletion.evalₐ J (n + 1) (G x)) :
    F = G := by
  refine RingHom.ext fun x => ?_
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [← factorPow_evalₐ J (Nat.le_succ n), ← factorPow_evalₐ J (Nat.le_succ n), H n x]

/-- **Reassembly principle.**  A ring map `Φ` between completions whose level `n+1` component
factors through *some* ring maps `lam n : R ⧸ I^(n+1) →+* S ⧸ J^(n+1)` sending base elements
`r` to `ψ r` is the completed map of `ψ`. -/
theorem eq_completionMap_of_levels (Φ : AdicCompletion I R →+* AdicCompletion J S)
    (lam : ∀ n : ℕ, R ⧸ I ^ (n + 1) →+* S ⧸ J ^ (n + 1))
    (hlam : ∀ n r, lam n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (ψ r))
    (hΦ : ∀ n x, AdicCompletion.evalₐ J (n + 1) (Φ x) = lam n (AdicCompletion.evalₐ I (n + 1) x)) :
    Φ = completionMap I J ψ h := by
  apply completion_ringHom_ext_succ
  intro n x
  have hl : lam n = levelMap I J ψ h (n + 1) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun r => by simp [hlam])
  rw [hΦ, evalₐ_completionMap, hl]

theorem completionMap_congr {ψ' : R →+* S} (e : ψ = ψ') (h' : I.map ψ' ≤ J) :
    completionMap I J ψ h = completionMap I J ψ' h' := by
  subst e; rfl

/-- Functoriality of completed maps. -/
theorem completionMap_comp {T : Type*} [CommRing T] (K : Ideal T) (χ : S →+* T)
    (h' : J.map χ ≤ K) (h'' : I.map (χ.comp ψ) ≤ K) :
    completionMap I K (χ.comp ψ) h'' = (completionMap J K χ h').comp (completionMap I J ψ h) := by
  symm
  apply eq_completionMap_of_levels I K (χ.comp ψ) h'' _ (fun n => levelMap I K (χ.comp ψ) h'' (n+1))
  · intro n r; simp
  · intro n x
    simp only [RingHom.comp_apply, evalₐ_completionMap]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
    rw [← hr]; simp

end Completion

/-- Ring maps out of a quotient of a localization are determined on base elements. -/
theorem quot_loc_ringHom_ext {A Ag X : Type*} [CommRing A] [CommRing Ag] [CommRing X]
    [Algebra A Ag] (M : Submonoid A) [IsLocalization M Ag] (K : Ideal Ag)
    {F G : Ag ⧸ K →+* X}
    (H : ∀ a : A, F (Ideal.Quotient.mk K (algebraMap A Ag a)) =
      G (Ideal.Quotient.mk K (algebraMap A Ag a))) : F = G := by
  apply Ideal.Quotient.ringHom_ext
  exact IsLocalization.ringHom_ext M (RingHom.ext H)

/-- Reassembly principle for completed localizations: it suffices that the level maps send
images of *base* elements `a : A` to the images of `φ a`. -/
theorem eq_completionMap_of_levels_loc {A Ag S : Type*} [CommRing A] [CommRing Ag] [CommRing S]
    [Algebra A Ag] (M : Submonoid A) [IsLocalization M Ag] (I : Ideal Ag) (J : Ideal S)
    (ψ : Ag →+* S) (h : I.map ψ ≤ J) (Φ : AdicCompletion I Ag →+* AdicCompletion J S)
    (lam : ∀ n : ℕ, Ag ⧸ I ^ (n + 1) →+* S ⧸ J ^ (n + 1))
    (hlam : ∀ n (a : A), lam n (Ideal.Quotient.mk _ (algebraMap A Ag a)) =
      Ideal.Quotient.mk _ (ψ (algebraMap A Ag a)))
    (hΦ : ∀ n x, AdicCompletion.evalₐ J (n + 1) (Φ x) = lam n (AdicCompletion.evalₐ I (n + 1) x)) :
    Φ = completionMap I J ψ h := by
  refine eq_completionMap_of_levels I J ψ h Φ lam (fun n r => ?_) hΦ
  have hl : lam n = levelMap I J ψ h (n + 1) :=
    quot_loc_ringHom_ext M _ (fun a => by rw [hlam, levelMap_mk])
  rw [hl, levelMap_mk]

/-! ## Localization lifts and derived ideal bounds -/

section Loc

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : A)

/-- The actual localization lift `A[g⁻¹] →+* B[(φ g)⁻¹]` of `φ`. -/
noncomputable abbrev locMap : Localization.Away g →+* Localization.Away (φ g) :=
  IsLocalization.Away.map _ _ φ g

@[simp] theorem locMap_algebraMap (a : A) :
    locMap φ g (algebraMap A _ a) = algebraMap B _ (φ a) :=
  IsLocalization.map_eq _ _

theorem locMap_comp_algebraMap :
    (locMap φ g).comp (algebraMap A (Localization.Away g)) =
      (algebraMap B (Localization.Away (φ g))).comp φ :=
  RingHom.ext (locMap_algebraMap φ g)

/-- The ideal bound for the localization lift, *derived* from `I.map φ ≤ J`. -/
theorem map_locIdeal_le (I : Ideal A) (J : Ideal B) (h : I.map φ ≤ J) :
    (I.map (algebraMap A (Localization.Away g))).map (locMap φ g) ≤
      J.map (algebraMap B (Localization.Away (φ g))) := by
  rw [Ideal.map_map, locMap_comp_algebraMap, ← Ideal.map_map]
  exact Ideal.map_mono h

theorem locIdeal_fg {I : Ideal A} (hI : I.FG) :
    (I.map (algebraMap A (Localization.Away g))).FG :=
  hI.map _

/-- Derived ideal bound for root-extended ideals: if `F ∘ ofA = ofB ∘ φ` (a checked
`forwardRoot_of`/`backwardRoot_of`-type formula) and `I.map φ ≤ J` (a checked
`forward_map_le`/`backward_map_le`-type bound), then `(I.map ofA).map F ≤ J.map ofB`. -/
theorem map_extendedIdeal_le {A' B' : Type*} [CommRing A'] [CommRing B']
    (ofA : A →+* A') (ofB : B →+* B') (F : A' →+* B') (hF : F.comp ofA = ofB.comp φ)
    (I : Ideal A) (J : Ideal B) (h : I.map φ ≤ J) :
    (I.map ofA).map F ≤ J.map ofB := by
  rw [Ideal.map_map, hF, ← Ideal.map_map]
  exact Ideal.map_mono h

/-- The completed localization lift (the algebraic side of the required conclusion). -/
noncomputable def completedLocMap (I : Ideal A) (J : Ideal B) (h : I.map φ ≤ J) :
    AdicCompletion (I.map (algebraMap A (Localization.Away g))) (Localization.Away g) →+*
      AdicCompletion (J.map (algebraMap B (Localization.Away (φ g)))) (Localization.Away (φ g)) :=
  completionMap _ _ (locMap φ g) (map_locIdeal_le φ g I J h)

end Loc

/-! ## K2 specialization -/

namespace RootData

variable {R0 R1 S : Type*} [CommRing R0] [CommRing R1] [CommRing S]
variable (D : RootData R0 R1 S)

/-- Equality of root basic opens (in `Spec Q` for any ring map `π : S →+* Q`, e.g. the quotient
by a power of the ideal of definition) from the root relation and the unit `T`. -/
theorem basicOpen_root_eq (hT : IsUnit D.T) {Q : Type*} [CommRing Q] (π : S →+* Q) :
    PrimeSpectrum.basicOpen (π (D.f D.xi0)) = PrimeSpectrum.basicOpen (π (D.b D.xi1)) := by
  ext p
  simp only [PrimeSpectrum.mem_basicOpen, D.root, map_mul, SetLike.mem_coe]
  have hu : π (D.T ^ 2) ∉ p.asIdeal := fun hm =>
    p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm ((hT.pow 2).map π))
  constructor
  · intro h1 h2; exact h1 (p.asIdeal.mul_mem_left _ h2)
  · intro h1 h2
    rcases p.isPrime.mem_or_mem h2 with h3 | h3
    · exact hu h3
    · exact h1 h3

theorem associated_root (hT : IsUnit D.T) : Associated (D.b D.xi1) (D.f D.xi0) :=
  ⟨hT.unit ^ 2, by rw [D.root, mul_comm]; simp⟩

/-- With `T` a unit, `L = S[(f xi0)⁻¹]` is also a localization away from `b xi1`. -/
theorem isLocalization_away_b (hT : IsUnit D.T) : IsLocalization.Away (D.b D.xi1) D.L :=
  IsLocalization.Away.of_associated (D.associated_root hT).symm

/-- The comparison `S[(b xi1)⁻¹] ≃ S[(f xi0)⁻¹] = L` (algebraic form of the equality of opens
`D(b xi1) = D(f xi0)`). -/
noncomputable def awayEquiv (hT : IsUnit D.T) : Localization.Away (D.b D.xi1) ≃ₐ[S] D.L :=
  haveI := D.isLocalization_away_b hT
  IsLocalization.algEquiv (Submonoid.powers (D.b D.xi1)) _ _

theorem awayEquiv_algebraMap (hT : IsUnit D.T) (s : S) :
    D.awayEquiv hT (algebraMap S _ s) = D.ell s :=
  (D.awayEquiv hT).commutes s

theorem awayEquiv_comp_algebraMap (hT : IsUnit D.T) :
    ((D.awayEquiv hT).toRingEquiv.toRingHom).comp (algebraMap S (Localization.Away (D.b D.xi1))) =
      D.ell :=
  RingHom.ext (D.awayEquiv_algebraMap hT)

theorem fOpen_eq_locMap : D.fOpen = locMap D.f D.xi0 :=
  (D.fOpen_unique _ (by rw [locMap_comp_algebraMap])).symm

/-- `bOpen` is the localization lift of `b` followed by the comparison of opens. -/
theorem bOpen_eq_awayEquiv_comp_locMap (hT : IsUnit D.T) :
    D.bOpen = ((D.awayEquiv hT).toRingEquiv.toRingHom).comp (locMap D.b D.xi1) := by
  symm
  apply D.bOpen_unique
  rw [RingHom.comp_assoc, locMap_comp_algebraMap, ← RingHom.comp_assoc,
    awayEquiv_comp_algebraMap]

/-- The comparison carries the extended ideal of definition onto the extended ideal in `L`. -/
theorem map_awayEquiv_ideal (hT : IsUnit D.T) (J : Ideal S) :
    (J.map (algebraMap S (Localization.Away (D.b D.xi1)))).map
        ((D.awayEquiv hT).toRingEquiv.toRingHom) = J.map D.ell := by
  rw [Ideal.map_map, awayEquiv_comp_algebraMap]

variable (I0 : Ideal R0) (I1 : Ideal R1) (J : Ideal S)

/-- The extended ideal of definition `J_L` on `L`. -/
abbrev JL : Ideal D.L := J.map D.ell

theorem fOpen_locIdeal_le (hf : I0.map D.f ≤ J) :
    (I0.map (algebraMap R0 (Localization.Away D.xi0))).map D.fOpen ≤ D.JL J := by
  rw [fOpen_eq_locMap]; exact map_locIdeal_le D.f D.xi0 I0 J hf

theorem bOpen_locIdeal_le (hb : I1.map D.b ≤ J) :
    (I1.map (algebraMap R1 (Localization.Away D.xi1))).map D.bOpen ≤ D.JL J := by
  rw [Ideal.map_map, bOpen_comp_algebraMap, ← Ideal.map_map]
  exact Ideal.map_mono hb

/-- Completed forward overlap map. -/
noncomputable def fHat (hf : I0.map D.f ≤ J) :
    AdicCompletion (I0.map (algebraMap R0 (Localization.Away D.xi0))) (Localization.Away D.xi0)
      →+* AdicCompletion (D.JL J) D.L :=
  completionMap _ _ D.fOpen (D.fOpen_locIdeal_le I0 J hf)

/-- Completed backward overlap map. -/
noncomputable def bHat (hb : I1.map D.b ≤ J) :
    AdicCompletion (I1.map (algebraMap R1 (Localization.Away D.xi1))) (Localization.Away D.xi1)
      →+* AdicCompletion (D.JL J) D.L :=
  completionMap _ _ D.bOpen (D.bOpen_locIdeal_le I1 J hb)

/-- `fHat` is the completed localization lift of `f` (target `L = S[(f xi0)⁻¹]`). -/
theorem fHat_eq_completedLocMap (hf : I0.map D.f ≤ J) :
    D.fHat I0 J hf = completedLocMap D.f D.xi0 I0 J hf := by
  exact completionMap_congr _ _ _ _ D.fOpen_eq_locMap _

/-- `bHat` is the completed comparison of opens composed with the completed localization lift
of `b` (target `S[(b xi1)⁻¹]`). -/
theorem bHat_eq_comp (hb : I1.map D.b ≤ J) (hT : IsUnit D.T) :
    D.bHat I1 J hb =
      (completionMap _ (D.JL J) ((D.awayEquiv hT).toRingEquiv.toRingHom)
          (le_of_eq (D.map_awayEquiv_ideal hT J))).comp
        (completedLocMap D.b D.xi1 I1 J hb) := by
  unfold bHat completedLocMap
  rw [← completionMap_comp]
  exact completionMap_congr _ _ _ _ (D.bOpen_eq_awayEquiv_comp_locMap hT) _
  rw [← D.bOpen_eq_awayEquiv_comp_locMap hT]
  exact D.bOpen_locIdeal_le I1 J hb

/-- Completed signed coordinate `tau0 / xi0`. -/
noncomputable def completedSigned0 :
    AdicCompletion (I0.map (algebraMap R0 (Localization.Away D.xi0))) (Localization.Away D.xi0) :=
  AdicCompletion.of _ _ D.signed0

/-- Completed signed coordinate `tau1 / xi1`. -/
noncomputable def completedSigned1 :
    AdicCompletion (I1.map (algebraMap R1 (Localization.Away D.xi1))) (Localization.Away D.xi1) :=
  AdicCompletion.of _ _ D.signed1

/-- **Completed signed-coordinate agreement** on the completed overlap. -/
theorem fHat_completedSigned0_eq_bHat_completedSigned1 (hf : I0.map D.f ≤ J)
    (hb : I1.map D.b ≤ J) :
    D.fHat I0 J hf (D.completedSigned0 I0) = D.bHat I1 J hb (D.completedSigned1 I1) := by
  rw [fHat, bHat, completedSigned0, completedSigned1, completionMap_of, completionMap_of,
    D.fOpen_signed0_eq_bOpen_signed1]

end RootData

end GateAKernels.Task2
