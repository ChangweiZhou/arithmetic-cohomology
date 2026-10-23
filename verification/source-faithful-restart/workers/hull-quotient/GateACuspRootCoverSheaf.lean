import GateACuspRootCover

/-!
# Gate A3: the glued cusp root cover is a sheaf of rings (abstract)

Continues `GateACuspRootCover`. For `0 < N`:

* every local root algebra `Γ(O)[t]/(t^N - θ_i)` has unique coordinates
  `x = Σ_{k<N} c_k t^k` (`coord`, `mk_coord`, `coord_natDegree_lt`), and restriction acts on
  coordinates by restricting each coefficient (`coord_localRes`);
* hence the presheaf `O ↦ Γ(O)[t]/(t^N - θ_i)` on `V_i` satisfies locality and gluing
  (`localAlg_eq_of_locally`, `localAlg_glue`), from the sheaf property of `𝒪_Y`;
* **the glued root cover satisfies the sheaf condition**: for an open cover `W ≤ ⨆ U_a`
  (`U_a ≤ W`) and sections `s_a ∈ rootCover U_a` that agree on all `U_a ∩ U_b`, there is a
  unique `r ∈ rootCover W` restricting to every `s_a` (`rootCover_existsUnique_gluing`).

Together with `GateACuspRootCover` (ring structure, restriction, `μ_N` action, local form) this
makes the glued root cover a sheaf of rings on `Y` with an `𝒪_Y`-algebra structure, locally
isomorphic to the local root algebras: the relative root cover of the section of `L^{⊗N}`.

SCOPE: abstract. No identification with EtTh's `R_N` is claimed here.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial

universe u

namespace Iut.SourceFaithful.GateACuspRootCover

open GateACuspRootAlgebra GateACuspRootSymmetry

variable {Y : LocallyRingedSpace.{u}}

/-! ### Locality and gluing in the structure sheaf -/

theorem sections_eq_of_locally {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {O : Opens Y.toPresheafedSpace} (hU : ∀ a, U a ≤ O) (hcov : O ≤ iSup U) (s t : Γy Y O)
    (h : ∀ a, ρ (hU a) s = ρ (hU a) t) : s = t :=
  Y.sheaf.eq_of_locally_eq' U O (fun a => homOfLE (hU a)) hcov s t h

theorem sections_glue {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {O : Opens Y.toPresheafedSpace} (hU : ∀ a, U a ≤ O) (hcov : O ≤ iSup U)
    (sf : ∀ a, Γy Y (U a))
    (hsf : ∀ a b, ρ (inf_le_left : U a ⊓ U b ≤ U a) (sf a) = ρ inf_le_right (sf b)) :
    ∃ s : Γy Y O, ∀ a, ρ (hU a) s = sf a := by
  obtain ⟨s, hs, -⟩ :=
    Y.sheaf.existsUnique_gluing' U O (fun a => homOfLE (hU a)) hcov sf hsf
  exact ⟨s, hs⟩

variable {ι : Type} {V : ι → Opens Y.toPresheafedSpace} {N : ℕ}

namespace CuspSectionData

variable (S : CuspSectionData V N)

/-! ### Coordinates of local root algebras -/

section Coord

theorem rootPolyMonic (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) :
    (X ^ N - C (S.θr i h) : (Γy Y O)[X]).Monic :=
  monic_X_pow_sub_C _ hN.ne'

/-- The coordinates `Σ_{k<N} c_k X^k` of an element of the local root algebra. -/
def coord (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) (x : S.LocalAlg i h) :
    (Γy Y O)[X] :=
  AdjoinRoot.modByMonicHom (S.rootPolyMonic hN i h) x

theorem mk_coord (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) (x : S.LocalAlg i h) :
    AdjoinRoot.mk _ (S.coord hN i h x) = x :=
  AdjoinRoot.mk_leftInverse _ x

theorem coord_mk (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) (p : (Γy Y O)[X]) :
    S.coord hN i h (AdjoinRoot.mk _ p) = p %ₘ (X ^ N - C (S.θr i h)) :=
  AdjoinRoot.modByMonicHom_mk _ _

theorem natDegree_lt_of_modByMonic (hN : 0 < N) {R : Type*} [CommRing R] (θ : R) (p : R[X]) :
    (p %ₘ (X ^ N - C θ)).natDegree < N := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (p %ₘ (X ^ N - C θ)) 0, natDegree_zero]; exact hN
  · have hm : (X ^ N - C θ : R[X]).Monic := monic_X_pow_sub_C θ hN.ne'
    have hd := degree_modByMonic_lt p hm
    rw [degree_X_pow_sub_C hN] at hd
    by_cases h0 : p %ₘ (X ^ N - C θ) = 0
    · rw [h0, natDegree_zero]; exact hN
    · rw [degree_eq_natDegree h0] at hd
      exact_mod_cast hd

theorem coord_natDegree_lt (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i)
    (x : S.LocalAlg i h) : (S.coord hN i h x).natDegree < N := by
  rw [← S.mk_coord hN i h x, coord_mk]
  exact natDegree_lt_of_modByMonic hN _ _

theorem modByMonic_eq_self_of_lt (hN : 0 < N) {R : Type*} [CommRing R] (θ : R) (p : R[X])
    (hp : p.natDegree < N) : p %ₘ (X ^ N - C θ) = p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hm : (X ^ N - C θ : R[X]).Monic := monic_X_pow_sub_C θ hN.ne'
    rw [modByMonic_eq_self_iff hm, degree_X_pow_sub_C hN]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)

theorem localRes_mk (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O)
    (p : (Γy Y O)[X]) :
    S.localRes i h h' (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map (ρ h')) := by
  have : (S.localRes i h h').comp (AdjoinRoot.mk _) =
      (AdjoinRoot.mk (X ^ N - C (S.θr i (h'.trans h)))).comp (mapRingHom (ρ h')) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, localRes_of, coe_mapRingHom, map_C]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, localRes_root, coe_mapRingHom, map_X]
  exact congrArg (fun φ => φ p) this

/-- **Restriction acts on coordinates coefficientwise.** -/
theorem coord_localRes (hN : 0 < N) (i : ι) {O O' : Opens Y.toPresheafedSpace} (h : O ≤ V i) (h' : O' ≤ O)
    (x : S.LocalAlg i h) :
    S.coord hN i (h'.trans h) (S.localRes i h h' x) = (S.coord hN i h x).map (ρ h') := by
  conv_lhs => rw [← S.mk_coord hN i h x]
  rw [localRes_mk, coord_mk]
  exact modByMonic_eq_self_of_lt hN _ _
    (lt_of_le_of_lt natDegree_map_le (S.coord_natDegree_lt hN i h x))

theorem localAlg_ext (hN : 0 < N) (i : ι) {O : Opens Y.toPresheafedSpace} (h : O ≤ V i)
    {x y : S.LocalAlg i h} (hxy : S.coord hN i h x = S.coord hN i h y) : x = y := by
  rw [← S.mk_coord hN i h x, ← S.mk_coord hN i h y, hxy]

/-- **Locality** for the local root algebras. -/
theorem localAlg_eq_of_locally (hN : 0 < N) (i : ι) {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) (hU : ∀ a, U a ≤ O) (hcov : O ≤ iSup U)
    (x y : S.LocalAlg i h) (hxy : ∀ a, S.localRes i h (hU a) x = S.localRes i h (hU a) y) :
    x = y := by
  refine S.localAlg_ext hN i h (Polynomial.ext fun k => ?_)
  refine sections_eq_of_locally U hU hcov _ _ fun a => ?_
  have := congrArg (fun z => (S.coord hN i _ z).coeff k) (hxy a)
  simp only [coord_localRes, coeff_map] at this
  exact this

/-- **Gluing** for the local root algebras. -/
theorem localAlg_glue (hN : 0 < N) (i : ι) {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {O : Opens Y.toPresheafedSpace} (h : O ≤ V i) (hU : ∀ a, U a ≤ O) (hcov : O ≤ iSup U)
    (xf : ∀ a, S.LocalAlg i ((hU a).trans h))
    (hxf : ∀ a b, S.localRes i ((hU a).trans h) (inf_le_left : U a ⊓ U b ≤ U a) (xf a) =
      S.localRes i ((hU b).trans h) (inf_le_right : U a ⊓ U b ≤ U b) (xf b)) :
    ∃ x : S.LocalAlg i h, ∀ a, S.localRes i h (hU a) x = xf a := by
  have hc : ∀ k : ℕ, ∃ s : Γy Y O, ∀ a, ρ (hU a) s = (S.coord hN i _ (xf a)).coeff k := by
    intro k
    refine sections_glue U hU hcov _ fun a b => ?_
    have := congrArg (fun z => (S.coord hN i _ z).coeff k) (hxf a b)
    simp only [coord_localRes, coeff_map] at this
    exact this
  choose c hc using hc
  refine ⟨AdjoinRoot.mk _ (∑ k ∈ Finset.range N, C (c k) * X ^ k), fun a => ?_⟩
  rw [localRes_mk, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hc]
  conv_rhs => rw [← S.mk_coord hN i _ (xf a)]
  congr 1
  exact (as_sum_range_C_mul_X_pow' _ (S.coord_natDegree_lt hN i _ (xf a))).symm
end Coord

/-! ### The sheaf condition for the glued root cover -/

section Sheaf

theorem iSup_inf_cover {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {W O : Opens Y.toPresheafedSpace} (hcov : W ≤ iSup U) (hO : O ≤ W) :
    O ≤ ⨆ a, O ⊓ U a := by
  rw [← inf_iSup_eq]
  exact le_inf le_rfl (hO.trans hcov)

/-- **Sheaf condition (unique gluing) for the glued root cover.** -/
theorem rootCover_existsUnique_gluing (hN : 0 < N) {α : Type u} (U : α → Opens Y.toPresheafedSpace)
    {W : Opens Y.toPresheafedSpace} (hU : ∀ a, U a ≤ W) (hcov : W ≤ iSup U)
    (s : ∀ a, S.rootCover (U a))
    (hs : ∀ a b, S.rootCoverRes (inf_le_left : U a ⊓ U b ≤ U a) (s a) =
      S.rootCoverRes (inf_le_right : U a ⊓ U b ≤ U b) (s b)) :
    ∃! r : S.rootCover W, ∀ a, S.rootCoverRes (hU a) r = s a := by
  -- pieces of `W ∩ V_i`
  have hP : ∀ i a, U a ⊓ V i ≤ W ⊓ V i := fun i a => inf_le_inf_right _ (hU a)
  have hPcov : ∀ i, W ⊓ V i ≤ ⨆ a, U a ⊓ V i := by
    intro i
    rw [← iSup_inf_eq]
    exact inf_le_inf_right _ hcov
  -- componentwise compatibility
  have hcomp : ∀ i a b,
      S.localRes i ((hP i a).trans inf_le_right) (inf_le_left : U a ⊓ V i ⊓ (U b ⊓ V i) ≤ _)
          ((s a : ∀ i, S.Comp (U a) i) i) =
        S.localRes i ((hP i b).trans inf_le_right) (inf_le_right : U a ⊓ V i ⊓ (U b ⊓ V i) ≤ _)
          ((s b : ∀ i, S.Comp (U b) i) i) := by
    intro i a b
    have e := congrArg (fun r : S.rootCover (U a ⊓ U b) =>
      S.localRes i (inf_le_right : U a ⊓ U b ⊓ V i ≤ V i)
        (show U a ⊓ V i ⊓ (U b ⊓ V i) ≤ U a ⊓ U b ⊓ V i by order)
        ((r : ∀ i, S.Comp (U a ⊓ U b) i) i)) (hs a b)
    simp only [rootCoverRes_apply] at e
    rw [← RingHom.comp_apply, ← RingHom.comp_apply (S.localRes i _ _), localRes_comp,
      localRes_comp] at e
    exact e
  have hglue := fun i => S.localAlg_glue hN i (fun a => U a ⊓ V i) inf_le_right (hP i) (hPcov i)
    (fun a => (s a : ∀ i, S.Comp (U a) i) i) (hcomp i)
  choose r hr using hglue
  -- compatibility of the glued family
  have hmem : r ∈ S.rootCover W := by
    rw [mem_rootCover]
    intro i j
    have hO : W ⊓ V i ⊓ V j ≤ ⨆ a, W ⊓ V i ⊓ V j ⊓ U a :=
      iSup_inf_cover U hcov (show W ⊓ V i ⊓ V j ≤ W by order)
    refine S.localAlg_eq_of_locally hN i (fun a => W ⊓ V i ⊓ V j ⊓ U a)
      (show W ⊓ V i ⊓ V j ≤ V i by order) (fun a => inf_le_left) hO _ _ fun a => ?_
    have hl : (S.localRes i (show W ⊓ V i ⊓ V j ≤ V i by order)
        (inf_le_left : W ⊓ V i ⊓ V j ⊓ U a ≤ _)).comp (S.leftMap W i j) =
        (S.localRes i (show U a ⊓ V i ⊓ V j ≤ V i by order)
          (show W ⊓ V i ⊓ V j ⊓ U a ≤ U a ⊓ V i ⊓ V j by order)).comp
          ((S.leftMap (U a) i j).comp (S.localRes i (inf_le_right : W ⊓ V i ≤ V i)
            (hP i a))) := by
      rw [leftMap, leftMap, localRes_comp, localRes_comp, localRes_comp]
    have hr' : (S.localRes i (show W ⊓ V i ⊓ V j ≤ V i by order)
        (inf_le_left : W ⊓ V i ⊓ V j ⊓ U a ≤ _)).comp (S.rightMap W i j) =
        (S.localRes i (show U a ⊓ V i ⊓ V j ≤ V i by order)
          (show W ⊓ V i ⊓ V j ⊓ U a ≤ U a ⊓ V i ⊓ V j by order)).comp
          ((S.rightMap (U a) i j).comp (S.localRes j (inf_le_right : W ⊓ V j ≤ V j)
            (hP j a))) := by
      rw [rightMap, rightMap, localRes_chartChange, chartChange_localRes, localRes_chartChange]
    have hsa := (S.mem_rootCover _).1 (s a).2 i j
    rw [← RingHom.comp_apply, hl, ← RingHom.comp_apply, hr', RingHom.comp_apply,
      RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hr i a, hr j a, hsa]
  refine ⟨⟨r, hmem⟩, fun a => Subtype.ext (funext fun i => ?_), ?_⟩
  · rw [rootCoverRes_apply]
    exact hr i a
  · intro r' hr''
    refine Subtype.ext (funext fun i => ?_)
    refine S.localAlg_eq_of_locally hN i (fun a => U a ⊓ V i) inf_le_right (hP i) (hPcov i)
      _ _ fun a => ?_
    rw [hr i a]
    have := congrArg (fun z : S.rootCover (U a) => (z : ∀ i, S.Comp (U a) i) i) (hr'' a)
    simp only [rootCoverRes_apply] at this
    exact this
end Sheaf

end CuspSectionData

end Iut.SourceFaithful.GateACuspRootCover
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.coord_localRes
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.localAlg_glue
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.rootCover_existsUnique_gluing
