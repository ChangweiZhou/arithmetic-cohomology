module

public import RequestProject.RelativeCanonical.ModuleRankFramesCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.ProjectiveFiniteness.ModuleSections
public import Mathlib.Algebra.Exact
public import Mathlib.LinearAlgebra.Pi

/-!
# Local rank frames for an actual short exact module-sheaf extension

For an actual short exact sequence `0 → L → Q → P → 0`, where `L` is
locally rank one and `P` has genuine local `ModuleRankFrameOn` frames of
rank `k`, construct such frames of `Q` of rank `k + 1`.

Lift the finitely many quotient-frame generators once near the chosen
point. Every subsequent linear section uses restrictions of those SAME
lifts. Mathlib's exact-sequence splitting gives the section equivalences;
their explicit forward formula proves restriction naturality. No unrelated
sectionwise choices, affine cohomology, or projectivity assumption is used.

Compilation and axiom status are recorded by the accompanying focused
gate/audit receipts. This is the local extension helper for the original
ordered-family quotient rank induction; it makes no assertion about
pushforward exactness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.ProjectiveFiniteness

namespace ArithCoh.Archimedean.OrderedFamily

variable {B : Scheme.{0}}

namespace LocalRankExtension

def sectionsMap {M N : B.Modules} (f : M ⟶ N) (W : B.Opens) :
    Γ(M, W) →ₗ[Γ(B, W)] Γ(N, W) where
  toFun := f.app W
  map_add' := fun a b => map_add (f.app W).hom a b
  map_smul' := fun a b => Scheme.Modules.Hom.app_smul f a b

theorem restriction_natural {M N : B.Modules} (f : M ⟶ N)
    {U W : B.Opens} (h : W ≤ U) (s : Γ(M, U)) :
    f.app W (M.presheaf.map (homOfLE h).op s) =
      N.presheaf.map (homOfLE h).op (f.app U s) :=
  ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf f).naturality (homOfLE h).op) s

theorem restrict_twice (M : B.Modules) {U V W : B.Opens}
    (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hWV).op
        (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def restrictRankFrame {M : B.Modules} {U V : B.Opens} {k : ℕ}
    (C : ModuleRankFrameOn M U k) (hVU : V ≤ U) :
    ModuleRankFrameOn M V k where
  e W hW := C.e W (hW.trans hVU)
  res W W' hW h s j := C.res W W' (hW.trans hVU) h s j

/-- A finite family of sections of the target of an actual epi has
simultaneous lifts on one neighborhood of the prescribed point. -/
theorem exists_common_local_lifts {M N : B.Modules} (f : M ⟶ N)
    [Epi f] {k : ℕ} (U : B.Opens) (p : Fin k → Γ(N, U))
    (x : B) (hx : x ∈ U) :
    ∃ (V : B.Opens) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : Fin k → Γ(M, V), ∀ j,
        f.app V (t j) = N.presheaf.map (homOfLE hVU).op (p j) := by
  classical
  choose V hVU hxV t ht using
    (fun j : Fin k => locally_surjective_of_epi f U (p j) x hx)
  let W : B.Opens :=
    ⟨(U : Set B) ∩ ⋂ j : Fin k, (V j : Set B),
      U.isOpen.inter (isOpen_iInter_of_finite (fun j => (V j).isOpen))⟩
  have hWU : W ≤ U := fun _ hy => hy.1
  have hWV (j : Fin k) : W ≤ V j :=
    fun _ hy => Set.mem_iInter.mp hy.2 j
  have hxW : x ∈ W := ⟨hx, Set.mem_iInter.mpr hxV⟩
  refine ⟨W, hWU, hxW,
    (fun j => M.presheaf.map (homOfLE (hWV j)).op (t j)), ?_⟩
  intro j
  rw [restriction_natural f (hWV j), ht j, restrict_twice]

/-- Head and tail coordinates, with an explicitly fixed ordering. -/
def succCoordinates (R : Type*) [CommRing R] (k : ℕ) :
    (Fin (k + 1) → R) ≃ₗ[R] (R × (Fin k → R)) where
  toFun v := (v 0, fun j => v j.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  right_inv z := by
    rcases z with ⟨a, v⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {S : ShortComplex B.Modules} {U : B.Opens} {k : ℕ}

/-- The linear section is built from the restrictions of one fixed family
of quotient-generator lifts, rather than chosen independently on opens. -/
def sectionFromLifts (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U)) (W : B.Opens) (hW : W ≤ U) :
    Γ(S.X₃, W) →ₗ[Γ(B, W)] Γ(S.X₂, W) :=
  ((LinearEquiv.piRing (Γ(B, W)) (Γ(S.X₂, W)) (Fin k) (Γ(B, W))).symm
    (fun j => S.X₂.presheaf.map (homOfLE hW).op (t j))).comp
      (C.e W hW).toLinearMap

theorem sectionFromLifts_apply (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U)) (W : B.Opens) (hW : W ≤ U)
    (p : Γ(S.X₃, W)) :
    sectionFromLifts C t W hW p =
      ∑ j : Fin k, C.e W hW p j •
        S.X₂.presheaf.map (homOfLE hW).op (t j) := by
  change (LinearEquiv.piRing (Γ(B, W)) (Γ(S.X₂, W)) (Fin k) (Γ(B, W))).symm
      (fun j => S.X₂.presheaf.map (homOfLE hW).op (t j)) (C.e W hW p) = _
  simp only [LinearEquiv.piRing_symm_apply]

theorem liftedGenerator_coordinates
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) (j : Fin k) :
    C.e W hW
      (S.g.app W (S.X₂.presheaf.map (homOfLE hW).op (t j))) =
        Pi.single j 1 := by
  classical
  ext l
  rw [restriction_natural S.g hW, ht j, C.res U W le_rfl hW]
  simp only [LinearEquiv.apply_symm_apply]
  by_cases h : j = l <;> simp [Pi.single_apply, h]

theorem sectionFromLifts_rightInverse
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) :
    sectionsMap S.g W ∘ₗ sectionFromLifts C t W hW = LinearMap.id := by
  classical
  ext p
  apply (C.e W hW).injective
  change C.e W hW (S.g.app W (sectionFromLifts C t W hW p)) = C.e W hW p
  rw [sectionFromLifts_apply]
  simp only [map_sum, Scheme.Modules.Hom.app_smul, map_smul]
  simp_rw [liftedGenerator_coordinates C t ht W hW]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]

theorem sections_exact (hS : S.ShortExact) (W : B.Opens) :
    Function.Exact (sectionsMap S.f W) (sectionsMap S.g W) := by
  intro b
  constructor
  · intro hb
    exact exists_app_eq_of_shortExact hS W b hb
  · rintro ⟨a, rfl⟩
    change S.g.app W (S.f.app W a) = 0
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, S.zero]
    rfl

def sectionsSplitting (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) :
    Γ(S.X₂, W) ≃ₗ[Γ(B, W)] (Γ(S.X₁, W) × Γ(S.X₃, W)) := by
  letI : Mono S.f := hS.mono_f
  exact ((sections_exact hS W).splitSurjectiveEquiv
    (app_injective_of_mono S.f W)
    ⟨sectionFromLifts C t W hW, sectionFromLifts_rightInverse C t ht W hW⟩).1

theorem sectionsSplitting_symm_apply (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) (a : Γ(S.X₁, W)) (p : Γ(S.X₃, W)) :
    (sectionsSplitting hS C t ht W hW).symm (a, p) =
      S.f.app W a + sectionFromLifts C t W hW p := rfl

def extensionForwardEquiv (hS : S.ShortExact)
    (A : ModuleTrivialOn S.X₁ U) (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) :
    (Fin (k + 1) → Γ(B, W)) ≃ₗ[Γ(B, W)] Γ(S.X₂, W) :=
  (succCoordinates (Γ(B, W)) k).trans
    ((LinearEquiv.prodCongr (A.e W hW).symm (C.e W hW).symm).trans
      (sectionsSplitting hS C t ht W hW).symm)

theorem extensionForwardEquiv_apply (hS : S.ShortExact)
    (A : ModuleTrivialOn S.X₁ U) (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W : B.Opens) (hW : W ≤ U) (v : Fin (k + 1) → Γ(B, W)) :
    extensionForwardEquiv hS A C t ht W hW v =
      S.f.app W ((A.e W hW).symm (v 0)) +
        ∑ j : Fin k, v j.succ • S.X₂.presheaf.map (homOfLE hW).op (t j) := by
  change S.f.app W ((A.e W hW).symm (v 0)) +
    sectionFromLifts C t W hW ((C.e W hW).symm (fun j => v j.succ)) = _
  rw [sectionFromLifts_apply, LinearEquiv.apply_symm_apply]

theorem extensionForwardEquiv_restrict (hS : S.ShortExact)
    (A : ModuleTrivialOn S.X₁ U) (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    (W W' : B.Opens) (hW : W ≤ U) (h : W' ≤ W)
    (v : Fin (k + 1) → Γ(B, W)) :
    S.X₂.presheaf.map (homOfLE h).op
        (extensionForwardEquiv hS A C t ht W hW v) =
      extensionForwardEquiv hS A C t ht W' (h.trans hW)
        (fun j => resO h (v j)) := by
  rw [extensionForwardEquiv_apply, extensionForwardEquiv_apply, map_add]
  congr 1
  · rw [← restriction_natural S.f h,
      ArithCoh.RelativeCanonical.ModuleTrivialOn.symm_res A W W' hW h]
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Scheme.Modules.map_smul, restrict_twice]
    rfl

/-- One family of actual quotient-generator lifts, together with the end
frames and the original exact row, gives a natural middle frame on ALL
subopens. Its restriction law is proved from its actual forward map. -/
def moduleRankFrameOn_of_shortExact_lifts (hS : S.ShortExact)
    (A : ModuleTrivialOn S.X₁ U) (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1)) :
    ModuleRankFrameOn S.X₂ U (k + 1) where
  e W hW := (extensionForwardEquiv hS A C t ht W hW).symm
  res W W' hW h s j := by
    have hc :
        (extensionForwardEquiv hS A C t ht W' (h.trans hW)).symm
          (S.X₂.presheaf.map (homOfLE h).op s) =
        (fun i => resO h ((extensionForwardEquiv hS A C t ht W hW).symm s i)) := by
      apply (extensionForwardEquiv hS A C t ht W' (h.trans hW)).injective
      rw [LinearEquiv.apply_symm_apply,
        ← extensionForwardEquiv_restrict hS A C t ht W W' hW h,
        LinearEquiv.apply_symm_apply]
    exact congrFun hc j

end LocalRankExtension

open LocalRankExtension

variable {S : ShortComplex B.Modules} {k : ℕ}

/-- The actual middle sheaf of a short exact sequence with a line as its
first term and a locally framed rank-k third term has local rank-(k+1)
frames. All lifts are obtained from the original epimorphism, on one
finite common neighborhood, and then restricted unchanged. -/
theorem locallyRankFrame_middle_of_shortExact (hS : S.ShortExact)
    (hL : LocallyRankOne S.X₁)
    (hP : ∀ x : B, ∃ V : B.Opens, x ∈ V ∧
      Nonempty (ModuleRankFrameOn S.X₃ V k)) :
    ∀ x : B, ∃ V : B.Opens, x ∈ V ∧
      Nonempty (ModuleRankFrameOn S.X₂ V (k + 1)) := by
  classical
  intro x
  obtain ⟨UL, hxL, ⟨A₀⟩⟩ :=
    ArithCoh.SerreLambda.localFrames_of_locallyRankOne S.X₁ hL x
  obtain ⟨UP, hxP, ⟨C₀⟩⟩ := hP x
  let U₀ : B.Opens := UL ⊓ UP
  let A : ModuleTrivialOn S.X₁ U₀ := A₀.mono inf_le_left
  let C : ModuleRankFrameOn S.X₃ U₀ k := restrictRankFrame C₀ inf_le_right
  let p : Fin k → Γ(S.X₃, U₀) :=
    fun j => (C.e U₀ le_rfl).symm (Pi.single j 1)
  letI : Epi S.g := hS.epi_g
  obtain ⟨V, hVU, hxV, t, ht⟩ :=
    exists_common_local_lifts S.g U₀ p x (show x ∈ U₀ from ⟨hxL, hxP⟩)
  let AV : ModuleTrivialOn S.X₁ V := A.mono hVU
  let CV : ModuleRankFrameOn S.X₃ V k := restrictRankFrame C hVU
  have ht' : ∀ j, S.g.app V (t j) = (CV.e V le_rfl).symm (Pi.single j 1) := by
    intro j
    apply (C.e V hVU).injective
    change C.e V hVU (S.g.app V (t j)) =
      C.e V hVU ((C.e V hVU).symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply, ht j]
    ext l
    rw [C.res U₀ V le_rfl hVU]
    simp only [p, LinearEquiv.apply_symm_apply]
    by_cases h : j = l <;> simp [Pi.single_apply, h]
  exact ⟨V, hxV, ⟨moduleRankFrameOn_of_shortExact_lifts hS AV CV t ht'⟩⟩

end ArithCoh.Archimedean.OrderedFamily
