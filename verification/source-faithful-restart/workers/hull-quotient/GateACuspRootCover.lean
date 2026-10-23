import GateACuspRootSymmetry
import Oka.Geometry.RingedSpace.LocallyRingedSpace.CocycleTwist

/-!
# Gate A3: gluing the local cusp root algebras into a presheaf of rings (abstract)

Let `Y` be a locally ringed space, `V : ι → Opens Y` a family of opens, `c` a cocycle on `V`
(the transition functions `g_ij` of a line `L`, sections satisfying `s_i = g_ij s_j`) and
`θ_i ∈ Γ(Y, V_i)` local coefficients of a section of `L^{⊗N}`:
`θ_i = g_ij^N θ_j` on `V_i ∩ V_j`. No unit assumption is made on the `θ_i`.

For every open `W` the ring `rootCover W` consists of the families
`r_i ∈ Γ(W ∩ V_i)[t_i]/(t_i^N - θ_i)` which agree on every `W ∩ V_i ∩ V_j` after the
identification `t_j = g_ji t_i` (so `t_i = g_ij t_j`: the roots form a section of `L` over
the cover). This is the gluing of the local root algebras along the line `L`:

* `rootCover W` is a subring of the product (`rootCover`), restriction along `W' ≤ W` is a ring
  homomorphism (`rootCoverRes`) and is functorial (`rootCoverRes_id`, `rootCoverRes_comp`), and
  the structure map `Γ(Y, W) → rootCover W` is compatible with restriction (`structureMap`,
  `rootCoverRes_structureMap`);
* the `μ_N` cover action `t_i ↦ ζ t_i` acts by ring automorphisms on every `rootCover W`,
  compatibly with restriction (`coverAction`, `coverAction_res`, `coverAction_mul`);
* **local form**: for `W ≤ V_k` the projection to the `k`-th component is a ring isomorphism
  `rootCover W ≃+* Γ(W ∩ V_k)[t]/(t^N - θ_k)` (`localIso`), equivariant for the cover action
  (`localIso_coverAction`). So on every member of the cover the glued object IS the local
  root algebra.

SCOPE: abstract gluing on a locally ringed space with a cover. The specialization to the actual
formal root chain is `GateAOriginalCuspRootCover`. No identification with EtTh's `R_N`, its
theta action, or the canonical `H`-monodromy is claimed here.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial

universe u

namespace Iut.SourceFaithful.GateACuspRootCover

open GateACuspRootAlgebra GateACuspRootSymmetry

variable {Y : LocallyRingedSpace.{u}}

/-- Sections of the structure sheaf. -/
abbrev Γy (Y : LocallyRingedSpace.{u}) (W : Opens Y.toPresheafedSpace) := Y.presheaf.obj (op W)

/-- Restriction of sections of the structure sheaf, as a ring homomorphism. -/
def ρ {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) : Γy Y W →+* Γy Y W' :=
  (Y.presheaf.map (homOfLE h).op).hom

theorem ρ_apply {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (x : Γy Y W) :
    ρ h x = TopCat.Presheaf.restrictOpen x W' h := rfl

theorem ρ_comp {W W' W'' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (h' : W'' ≤ W') :
    (ρ h').comp (ρ h) = ρ (h'.trans h) := by
  rw [ρ, ρ, ρ, ← CommRingCat.hom_comp, ← Functor.map_comp]; rfl

theorem ρ_comp_apply {W W' W'' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (h' : W'' ≤ W')
    (x : Γy Y W) : ρ h' (ρ h x) = ρ (h'.trans h) x := by
  rw [← ρ_comp h h']; rfl

theorem ρ_self {W : Opens Y.toPresheafedSpace} (h : W ≤ W) : ρ h = RingHom.id (Γy Y W) := by
  rw [ρ, show homOfLE h = 𝟙 W from rfl, op_id, CategoryTheory.Functor.map_id]; rfl

variable {ι : Type} {V : ι → Opens Y.toPresheafedSpace}

/-- Gluing data of a section of `L^{⊗N}`: a line cocycle `c` and local coefficients `θ` with
`θ_i = g_ij^N θ_j` on `V_i ∩ V_j`. -/
structure CuspSectionData (V : ι → Opens Y.toPresheafedSpace) (N : ℕ) where
  /-- the cocycle of the line `L` (`s_i = g_ij s_j`) -/
  c : LocallyRingedSpace.ModCocycle V
  /-- the local coefficients of the section of `L^{⊗N}` -/
  θ : ∀ i, Γy Y (V i)
  compat : ∀ i j, ρ (inf_le_left : V i ⊓ V j ≤ V i) (θ i) =
    c.g i j ^ N * ρ (inf_le_right : V i ⊓ V j ≤ V j) (θ j)

variable {N : ℕ} (S : CuspSectionData V N)

namespace CuspSectionData

/-- The coefficient `θ_i` restricted to an open `O ≤ V_i`. -/
def θr (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) : Γy Y O := ρ h (S.θ i)

/-- The transition `g_ij` restricted to an open `O ≤ V_i ∩ V_j`. -/
def gr (i j : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i ⊓ V j) : Γy Y O := ρ h (S.c.g i j)

theorem θr_res (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O) :
    ρ h' (S.θr i h) = S.θr i (h'.trans h) := ρ_comp_apply _ _ _

theorem gr_res (i j : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i ⊓ V j) (h' : O' ≤ O) :
    ρ h' (S.gr i j h) = S.gr i j (h'.trans h) := ρ_comp_apply _ _ _

/-- The transition law on any open of the overlap: `θ_i = g_ij^N θ_j`. -/
theorem θr_compat (i j : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i ⊓ V j) :
    S.θr i (h.trans inf_le_left) = S.gr i j h ^ N * S.θr j (h.trans inf_le_right) := by
  have := congrArg (ρ h) (S.compat i j)
  rw [map_mul, map_pow, ρ_comp_apply, ρ_comp_apply] at this
  exact this

theorem gr_mul (i j k : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i ⊓ V j ⊓ V k) :
    S.gr i j (h.trans (by order)) * S.gr j k (h.trans (by order)) =
      S.gr i k (h.trans (by order)) := by
  have := S.c.mul_res i j k O h
  simpa only [gr, ρ_apply] using this

theorem gr_self (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i ⊓ V i) :
    S.gr i i h = 1 := by
  rw [gr, S.c.self, map_one]

/-- The local root algebra on `O ≤ V_i`: `Γ(O)[t]/(t^N - θ_i)`. -/
abbrev LocalAlg (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) :=
  RootAlg (S.θr i h) N

/-- Restriction of a local root algebra to a smaller open (`t ↦ t`). -/
def localRes (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O) :
    S.LocalAlg i h →+* S.LocalAlg i (h'.trans h) :=
  baseLift (ρ h') 1 (by rw [one_pow, one_mul, θr_res])

/-- Change of chart on `O ≤ V_i ∩ V_j`: from the `j`-chart to the `i`-chart, `t_j ↦ g_ji t_i`. -/
def chartChange (i j : ι) {O O' : Opens Y.toPresheafedSpace} (hO : O ≤ V j) (h' : O' ≤ O)
    (hij : O' ≤ V j ⊓ V i) : S.LocalAlg j hO →+* S.LocalAlg i (hij.trans inf_le_right) :=
  baseLift (ρ h') (S.gr j i hij) (by
    rw [θr_res, S.θr_compat j i hij])

/-- The local components of `W` on the overlaps `W ∩ V_i ∩ V_j`, seen in the `i`-chart. -/
def overlapOpen (W : Opens Y.toPresheafedSpace) (i j : ι) : Opens Y.toPresheafedSpace :=
  W ⊓ V i ⊓ V j

/-- The ring `Γ(W ∩ V_i)[t]/(t^N - θ_i)`. -/
abbrev Comp (W : Opens Y.toPresheafedSpace) (i : ι) := S.LocalAlg i (inf_le_right : W ⊓ V i ≤ V i)

/-- Left map to the overlap: restriction of the `i`-component. -/
def leftMap (W : Opens Y.toPresheafedSpace) (i j : ι) :
    S.Comp W i →+* S.LocalAlg i (show W ⊓ V i ⊓ V j ≤ V i by order) :=
  S.localRes i inf_le_right (show W ⊓ V i ⊓ V j ≤ W ⊓ V i by order)

/-- Right map to the overlap: restriction of the `j`-component followed by `t_j ↦ g_ji t_i`. -/
def rightMap (W : Opens Y.toPresheafedSpace) (i j : ι) :
    S.Comp W j →+* S.LocalAlg i (show W ⊓ V i ⊓ V j ≤ V i by order) :=
  S.chartChange i j inf_le_right (show W ⊓ V i ⊓ V j ≤ W ⊓ V j by order)
    (show W ⊓ V i ⊓ V j ≤ V j ⊓ V i by order)

/-- **The glued root cover over `W`**: compatible families of local root algebra elements. -/
def rootCover (W : Opens Y.toPresheafedSpace) : Subring (∀ i, S.Comp W i) :=
  ⨅ (i : ι) (j : ι), RingHom.eqLocus ((S.leftMap W i j).comp (Pi.evalRingHom _ i))
    ((S.rightMap W i j).comp (Pi.evalRingHom _ j))

theorem mem_rootCover {W : Opens Y.toPresheafedSpace} (r : ∀ i, S.Comp W i) :
    r ∈ S.rootCover W ↔ ∀ i j, S.leftMap W i j (r i) = S.rightMap W i j (r j) := by
  simp [rootCover, Subring.mem_iInf, RingHom.mem_eqLocus]

/-! ### Generator calculus -/

omit S in
theorem rootActionHom_congr {A : Type*} [CommRing A] {θ : A} {a b : A} {ha : a ^ N = 1}
    {hb : b ^ N = 1} (h : a = b) : rootActionHom θ N a ha = rootActionHom θ N b hb := by
  subst h; rfl

theorem rootHom_ext {A B : Type*} [CommRing A] [CommRing B] {θ : A}
    {φ ψ : RootAlg θ N →+* B} (h1 : ∀ a, φ (AdjoinRoot.of _ a) = ψ (AdjoinRoot.of _ a))
    (h2 : φ (AdjoinRoot.root _) = ψ (AdjoinRoot.root _)) : φ = ψ :=
  AdjoinRoot.ringHom_ext (RingHom.ext h1) h2

theorem localRes_of (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O)
    (a : Γy Y O) : S.localRes i h h' (AdjoinRoot.of _ a) = AdjoinRoot.of _ (ρ h' a) :=
  baseLift_of _ _ _ _

theorem localRes_root (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O) :
    S.localRes i h h' (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [localRes, baseLift_root, map_one, one_mul]

theorem chartChange_of (i j : ι) {O O' : Opens Y.toPresheafedSpace} (hO : O ≤ V j) (h' : O' ≤ O)
    (hij : O' ≤ V j ⊓ V i) (a : Γy Y O) :
    S.chartChange i j hO h' hij (AdjoinRoot.of _ a) = AdjoinRoot.of _ (ρ h' a) :=
  baseLift_of _ _ _ _

theorem chartChange_root (i j : ι) {O O' : Opens Y.toPresheafedSpace} (hO : O ≤ V j)
    (h' : O' ≤ O) (hij : O' ≤ V j ⊓ V i) :
    S.chartChange i j hO h' hij (AdjoinRoot.root _) =
      AdjoinRoot.of _ (S.gr j i hij) * AdjoinRoot.root _ :=
  baseLift_root _ _ _

theorem localRes_comp (i : ι) {O O' O'' : Opens Y.toPresheafedSpace} (h : O ≤ V i)
    (h' : O' ≤ O) (h'' : O'' ≤ O') :
    (S.localRes i (h'.trans h) h'').comp (S.localRes i h h') = S.localRes i h (h''.trans h') := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, localRes_of, ρ_comp_apply]
  · simp only [RingHom.comp_apply, localRes_root]

theorem localRes_self (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) :
    S.localRes i h le_rfl = RingHom.id _ := by
  refine rootHom_ext (fun a => ?_) ?_
  · rw [localRes_of, ρ_self]; rfl
  · rw [localRes_root]; rfl

theorem localRes_chartChange (i j : ι) {O O' O'' : Opens Y.toPresheafedSpace} (hO : O ≤ V j)
    (h' : O' ≤ O) (hij : O' ≤ V j ⊓ V i) (h'' : O'' ≤ O') :
    (S.localRes i (hij.trans inf_le_right) h'').comp (S.chartChange i j hO h' hij) =
      S.chartChange i j hO (h''.trans h') (h''.trans hij) := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, localRes_of, chartChange_of, ρ_comp_apply]
  · simp only [RingHom.comp_apply, chartChange_root, map_mul, localRes_of, localRes_root,
      gr_res]

theorem chartChange_localRes (i j : ι) {O O' O'' : Opens Y.toPresheafedSpace} (hO : O ≤ V j)
    (h' : O' ≤ O) (h'' : O'' ≤ O') (hij : O'' ≤ V j ⊓ V i) :
    (S.chartChange i j (h'.trans hO) h'' hij).comp (S.localRes j hO h') =
      S.chartChange i j hO (h''.trans h') hij := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, localRes_of, chartChange_of, ρ_comp_apply]
  · simp only [RingHom.comp_apply, chartChange_root, localRes_root]

theorem chartChange_comp (i j k : ι) {O O' O'' : Opens Y.toPresheafedSpace} (hO : O ≤ V k)
    (h' : O' ≤ O) (hjk : O' ≤ V k ⊓ V j) (h'' : O'' ≤ O') (hij : O'' ≤ V j ⊓ V i)
    (hik : O'' ≤ V k ⊓ V i) (hkji : O'' ≤ V k ⊓ V j ⊓ V i) :
    (S.chartChange i j (hjk.trans inf_le_right) h'' hij).comp (S.chartChange j k hO h' hjk) =
      S.chartChange i k hO (h''.trans h') hik := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, chartChange_of, ρ_comp_apply]
  · rw [RingHom.comp_apply, chartChange_root, map_mul, chartChange_of, chartChange_root,
      chartChange_root, gr_res, ← mul_assoc, ← map_mul, S.gr_mul k j i hkji]

/-! ### Restriction of the glued root cover -/

/-- Componentwise restriction along `W' ≤ W`. -/
def famRes {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) :
    (∀ i, S.Comp W i) →+* (∀ i, S.Comp W' i) :=
  RingHom.pi fun i => (S.localRes i (inf_le_right : W ⊓ V i ≤ V i)
    (show W' ⊓ V i ≤ W ⊓ V i by order)).comp (Pi.evalRingHom _ i)

theorem famRes_apply {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (r : ∀ i, S.Comp W i)
    (i : ι) : S.famRes h r i = S.localRes i inf_le_right (show W' ⊓ V i ≤ W ⊓ V i by order) (r i) :=
  rfl

theorem famRes_mem {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) {r : ∀ i, S.Comp W i}
    (hr : r ∈ S.rootCover W) : S.famRes h r ∈ S.rootCover W' := by
  rw [mem_rootCover] at hr ⊢
  intro i j
  have e1 : (S.leftMap W' i j).comp (S.localRes i inf_le_right
      (show W' ⊓ V i ≤ W ⊓ V i by order)) =
      (S.localRes i (show W ⊓ V i ⊓ V j ≤ V i by order)
        (show W' ⊓ V i ⊓ V j ≤ W ⊓ V i ⊓ V j by order)).comp (S.leftMap W i j) := by
    rw [leftMap, leftMap, localRes_comp, localRes_comp]
  have e2 : (S.rightMap W' i j).comp (S.localRes j inf_le_right
      (show W' ⊓ V j ≤ W ⊓ V j by order)) =
      (S.localRes i (show W ⊓ V i ⊓ V j ≤ V i by order)
        (show W' ⊓ V i ⊓ V j ≤ W ⊓ V i ⊓ V j by order)).comp (S.rightMap W i j) := by
    rw [rightMap, rightMap, chartChange_localRes, localRes_chartChange]
  rw [famRes_apply, famRes_apply, ← RingHom.comp_apply, e1, ← RingHom.comp_apply (S.rightMap W' i j),
    e2, RingHom.comp_apply, RingHom.comp_apply, hr i j]

/-- **Restriction of the glued root cover along `W' ≤ W` is a ring homomorphism.** -/
def rootCoverRes {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) :
    S.rootCover W →+* S.rootCover W' :=
  (S.famRes h).restrict (S.rootCover W) (S.rootCover W') fun _ hr => S.famRes_mem h hr

theorem rootCoverRes_apply {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (r : S.rootCover W)
    (i : ι) : (S.rootCoverRes h r : ∀ i, S.Comp W' i) i =
      S.localRes i inf_le_right (show W' ⊓ V i ≤ W ⊓ V i by order) ((r : ∀ i, S.Comp W i) i) :=
  rfl

theorem rootCoverRes_id (W : Opens Y.toPresheafedSpace) :
    S.rootCoverRes (le_refl W) = RingHom.id _ := by
  refine RingHom.ext fun r => Subtype.ext (funext fun i => ?_)
  rw [rootCoverRes_apply, localRes_self]; rfl

theorem rootCoverRes_comp {W W' W'' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (h' : W'' ≤ W') :
    (S.rootCoverRes h').comp (S.rootCoverRes h) = S.rootCoverRes (h'.trans h) := by
  refine RingHom.ext fun r => Subtype.ext (funext fun i => ?_)
  rw [RingHom.comp_apply, rootCoverRes_apply, rootCoverRes_apply, rootCoverRes_apply,
    ← RingHom.comp_apply, localRes_comp]

/-! ### The structure map -/

/-- The structure map `Γ(Y, W) → rootCover W`, `a ↦ (a|_{W ∩ V_i})_i`. -/
def structureMap (W : Opens Y.toPresheafedSpace) : Γy Y W →+* S.rootCover W :=
  (RingHom.pi fun i => (AdjoinRoot.of _).comp (ρ (inf_le_left : W ⊓ V i ≤ W))).codRestrict
    (S.rootCover W) fun a => by
      rw [mem_rootCover]
      intro i j
      simp only [RingHom.pi_apply, RingHom.comp_apply, leftMap, rightMap, localRes_of,
        chartChange_of, ρ_comp_apply]

theorem structureMap_apply (W : Opens Y.toPresheafedSpace) (a : Γy Y W) (i : ι) :
    (S.structureMap W a : ∀ i, S.Comp W i) i = AdjoinRoot.of _ (ρ inf_le_left a) := rfl

theorem rootCoverRes_structureMap {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (a : Γy Y W) :
    S.rootCoverRes h (S.structureMap W a) = S.structureMap W' (ρ h a) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [rootCoverRes_apply, structureMap_apply, structureMap_apply, localRes_of, ρ_comp_apply,
    ρ_comp_apply]

/-! ### The `μ_N` cover action -/

section Action
variable {W : Opens Y.toPresheafedSpace} (ζ : Γy Y W) (hζ : ζ ^ N = 1)

omit S in
include hζ in
theorem ρ_rootOfUnity {O : Opens Y.toPresheafedSpace} (h : O ≤ W) : ρ h ζ ^ N = 1 := by
  rw [← map_pow, hζ, map_one]

/-- The cover action `t_i ↦ ζ t_i` on the `i`-th local component. -/
def compAction (i : ι) : S.Comp W i →+* S.Comp W i :=
  rootActionHom _ N (ρ (inf_le_left : W ⊓ V i ≤ W) ζ) (ρ_rootOfUnity ζ hζ _)

theorem leftMap_compAction (i j : ι) :
    (S.leftMap W i j).comp (S.compAction ζ hζ i) =
      (rootActionHom _ N (ρ (show W ⊓ V i ⊓ V j ≤ W by order) ζ) (ρ_rootOfUnity ζ hζ _)).comp
        (S.leftMap W i j) := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, compAction, rootActionHom_of, leftMap, localRes_of]
  · simp only [RingHom.comp_apply, compAction, rootActionHom_root, leftMap, localRes_root,
      map_mul, localRes_of, ρ_comp_apply]

theorem rightMap_compAction (i j : ι) :
    (S.rightMap W i j).comp (S.compAction ζ hζ j) =
      (rootActionHom _ N (ρ (show W ⊓ V i ⊓ V j ≤ W by order) ζ) (ρ_rootOfUnity ζ hζ _)).comp
        (S.rightMap W i j) := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, compAction, rootActionHom_of, rightMap, chartChange_of]
  · simp only [RingHom.comp_apply, compAction, rootActionHom_root, rightMap, chartChange_root,
      map_mul, chartChange_of, ρ_comp_apply, rootActionHom_of]
    ring

/-- **The `μ_N` cover action on the glued root cover over `W`**, `t ↦ ζ t`. -/
def coverAction : S.rootCover W →+* S.rootCover W :=
  ((RingHom.pi fun i => (S.compAction ζ hζ i).comp (Pi.evalRingHom _ i)).restrict
    (S.rootCover W) (S.rootCover W)) fun r hr => by
      rw [mem_rootCover] at hr ⊢
      intro i j
      simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply]
      rw [← RingHom.comp_apply (S.leftMap W i j), leftMap_compAction,
        ← RingHom.comp_apply (S.rightMap W i j), rightMap_compAction, RingHom.comp_apply,
        RingHom.comp_apply, hr i j]

theorem coverAction_apply (r : S.rootCover W) (i : ι) :
    (S.coverAction ζ hζ r : ∀ i, S.Comp W i) i = S.compAction ζ hζ i ((r : ∀ i, S.Comp W i) i) :=
  rfl

/-- Composition of cover actions is multiplication of the roots of unity. -/
theorem coverAction_mul (η : Γy Y W) (hη : η ^ N = 1) :
    (S.coverAction ζ hζ).comp (S.coverAction η hη) =
      S.coverAction (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) := by
  refine RingHom.ext fun r => Subtype.ext (funext fun i => ?_)
  simp only [RingHom.comp_apply, coverAction_apply, compAction]
  rw [← RingHom.comp_apply (rootActionHom _ N _ _), rootActionHom_mul]
  exact congrArg (fun φ => φ ((r : ∀ i, S.Comp W i) i))
    (rootActionHom_congr (map_mul (ρ (inf_le_left : W ⊓ V i ≤ W)) ζ η).symm)

theorem coverAction_one : S.coverAction (1 : Γy Y W) (one_pow N) = RingHom.id _ := by
  refine RingHom.ext fun r => Subtype.ext (funext fun i => ?_)
  simp only [coverAction_apply, compAction, map_one, rootActionHom_one]
  rfl

/-- The cover action fixes the structure map. -/
theorem coverAction_structureMap (a : Γy Y W) :
    S.coverAction ζ hζ (S.structureMap W a) = S.structureMap W a := by
  refine Subtype.ext (funext fun i => ?_)
  rw [coverAction_apply, structureMap_apply, compAction, rootActionHom_of]

/-- **The cover action commutes with restriction.** -/
theorem coverAction_res {W' : Opens Y.toPresheafedSpace} (h : W' ≤ W) (r : S.rootCover W) :
    S.rootCoverRes h (S.coverAction ζ hζ r) =
      S.coverAction (ρ h ζ) (ρ_rootOfUnity ζ hζ h) (S.rootCoverRes h r) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [rootCoverRes_apply, coverAction_apply, coverAction_apply, rootCoverRes_apply,
    ← RingHom.comp_apply, ← RingHom.comp_apply (S.compAction _ _ i)]
  congr 1
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, compAction, rootActionHom_of, localRes_of]
  · simp only [RingHom.comp_apply, compAction, rootActionHom_root, localRes_root, map_mul,
      localRes_of, ρ_comp_apply]
end Action

/-! ### Local form on a member of the cover -/

section Local
variable {W : Opens Y.toPresheafedSpace} {k : ι} (hk : W ≤ V k)

/-- The `k`-chart element transported to the `i`-th component (`t_k ↦ g_ki t_i`). -/
def fromChart (i : ι) : S.Comp W k →+* S.Comp W i :=
  S.chartChange i k inf_le_right (show W ⊓ V i ≤ W ⊓ V k by
    exact le_inf inf_le_left (inf_le_left.trans hk)) (show W ⊓ V i ≤ V k ⊓ V i by
    exact le_inf (inf_le_left.trans hk) inf_le_right)

theorem fromChart_mem (x : S.Comp W k) : (fun i => S.fromChart hk i x) ∈ S.rootCover W := by
  rw [mem_rootCover]
  intro i j
  have hkji : W ⊓ V i ⊓ V j ≤ V k ⊓ V j ⊓ V i :=
    le_inf (le_inf ((inf_le_left.trans inf_le_left).trans hk) inf_le_right)
      (inf_le_left.trans inf_le_right)
  have e1 : (S.leftMap W i j).comp (S.fromChart hk i) =
      S.chartChange i k inf_le_right (show W ⊓ V i ⊓ V j ≤ W ⊓ V k by
        exact le_inf (inf_le_left.trans inf_le_left) (hkji.trans (inf_le_left.trans inf_le_left)))
        (hkji.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)) := by
    rw [leftMap, fromChart, localRes_chartChange]
  have e2 : (S.rightMap W i j).comp (S.fromChart hk j) =
      S.chartChange i k inf_le_right (show W ⊓ V i ⊓ V j ≤ W ⊓ V k by
        exact le_inf (inf_le_left.trans inf_le_left) (hkji.trans (inf_le_left.trans inf_le_left)))
        (hkji.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)) := by
    rw [rightMap, fromChart, chartChange_comp S i j k _ _ _ _ _ _ hkji]
  change (S.leftMap W i j).comp (S.fromChart hk i) x = (S.rightMap W i j).comp (S.fromChart hk j) x
  rw [e1, e2]

/-- The inverse of the projection: extend a `k`-chart element to a compatible family. -/
def extend : S.Comp W k →+* S.rootCover W :=
  (RingHom.pi fun i => S.fromChart hk i).codRestrict (S.rootCover W) fun x => S.fromChart_mem hk x

/-- Projection of the glued root cover to the `k`-th component. -/
def proj (k : ι) : S.rootCover W →+* S.Comp W k :=
  (Pi.evalRingHom _ k).comp (S.rootCover W).subtype

theorem proj_extend : (S.proj k).comp (S.extend hk) = RingHom.id _ := by
  refine rootHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, proj, extend, Subring.coe_subtype, Pi.evalRingHom_apply,
      RingHom.codRestrict_apply, RingHom.pi_apply, fromChart, chartChange_of, ρ_self,
      RingHom.id_apply]
  · simp only [RingHom.comp_apply, proj, extend, Subring.coe_subtype, Pi.evalRingHom_apply,
      RingHom.codRestrict_apply, RingHom.pi_apply, fromChart, chartChange_root, gr_self, map_one,
      one_mul, RingHom.id_apply]

theorem extend_proj (r : S.rootCover W) : S.extend hk (S.proj k r) = r := by
  have hr := (S.mem_rootCover _).1 r.2
  refine Subtype.ext (funext fun i => ?_)
  have hO : W ⊓ V i ≤ W ⊓ V i ⊓ V k :=
    le_inf le_rfl (inf_le_left.trans hk)
  have e := congrArg (S.localRes i (show W ⊓ V i ⊓ V k ≤ V i by order) hO) (hr i k)
  have e1 : (S.localRes i (show W ⊓ V i ⊓ V k ≤ V i by order) hO).comp (S.leftMap W i k) =
      RingHom.id _ := by
    rw [leftMap, localRes_comp, localRes_self]
  have e2 : (S.localRes i (show W ⊓ V i ⊓ V k ≤ V i by order) hO).comp (S.rightMap W i k) =
      S.fromChart hk i := by
    rw [rightMap, localRes_chartChange]; rfl
  rw [← RingHom.comp_apply, e1, ← RingHom.comp_apply, e2] at e
  exact e.symm

/-- **Local form**: on `W ≤ V_k` the glued root cover is the local root algebra
`Γ(W ∩ V_k)[t]/(t^N - θ_k)`. -/
def localIso : S.rootCover W ≃+* S.Comp W k :=
  RingEquiv.ofRingHom (S.proj k) (S.extend hk) (S.proj_extend hk)
    (RingHom.ext fun r => S.extend_proj hk r)

theorem localIso_apply (r : S.rootCover W) :
    S.localIso hk r = (r : ∀ i, S.Comp W i) k := rfl

/-- The local form is equivariant for the cover action. -/
theorem localIso_coverAction (ζ : Γy Y W) (hζ : ζ ^ N = 1) (r : S.rootCover W) :
    S.localIso hk (S.coverAction ζ hζ r) = S.compAction ζ hζ k (S.localIso hk r) := rfl
end Local

end CuspSectionData

end Iut.SourceFaithful.GateACuspRootCover
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.rootCoverRes_comp
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.rootCoverRes_structureMap
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.coverAction_res
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.coverAction_mul
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.localIso
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.localIso_coverAction
