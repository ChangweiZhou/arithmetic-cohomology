module

public import RequestProject.Projective.P1Structure
public import RequestProject.Projective.KrullDimCover

/-!
# Round 4E: the fibres of `ℙ¹_R → Spec R` have dimension one

`p1Struct_fiber_dim : topologicalKrullDim ((p1Struct R).fiber s) = 1` for every point `s`.

Proof: the fibre is homeomorphic to `f⁻¹{s} ⊆ ℙ¹_R`, which is covered by its intersections with
`D₊(X₀)`, `D₊(X₁)`.  Each intersection embeds into the fibre of `Spec R[t] → Spec R` over `s`,
which is homeomorphic to `Spec (κ(s) ⊗ R[t]) = Spec κ(s)[t]`, of Krull dimension one; the fibre
of `Spec R[t]` also embeds into `f⁻¹{s}` through the chart `D₊(X₀)`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Topology

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- The fibre of `Spec R[t] → Spec R` over any prime has Krull dimension one. -/
theorem polyFiber_dim (p : PrimeSpectrum R) :
    topologicalKrullDim (PrimeSpectrum.comap (algebraMap R (Polynomial R)) ⁻¹' {p}) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
      (PrimeSpectrum.preimageHomeomorphFiber R (Polynomial R) p).isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← ringKrullDim_eq_of_ringEquiv (polyEquivTensor R p.asIdeal.ResidueField).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

variable {R}

/-- Chart point: from a prime of `R[t]` to a point of `Spec (Away Xᵢ)`. -/
abbrev chartPt {i j : Fin 2} (hij : i ≠ j) (q : PrimeSpectrum (Polynomial R)) :
    PrimeSpectrum (Away (P1Grading R) (Xc i)) :=
  PrimeSpectrum.comap (chartEquiv (R := R) i j hij).toRingHom q

/-- From a point of `Spec (Away Xᵢ)` to a prime of `R[t]`. -/
abbrev chartPt' {i j : Fin 2} (hij : i ≠ j) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    PrimeSpectrum (Polynomial R) :=
  PrimeSpectrum.comap (chartEquiv (R := R) i j hij).symm.toRingHom P

lemma cst_eq_comp {i j : Fin 2} (hij : i ≠ j) :
    cst (R := R) (Xc i) = (chartEquiv (R := R) i j hij).symm.toRingHom.comp Polynomial.C := by
  refine RingHom.ext fun r => ?_
  apply (chartEquiv (R := R) i j hij).injective
  simp

lemma comap_C_chartPt' {i j : Fin 2} (hij : i ≠ j) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    PrimeSpectrum.comap (algebraMap R (Polynomial R)) (chartPt' hij P) =
      PrimeSpectrum.comap (cst (R := R) (Xc i)) P := by
  rw [cst_eq_comp hij]
  rfl

lemma comap_cst_chartPt {i j : Fin 2} (hij : i ≠ j) (q : PrimeSpectrum (Polynomial R)) :
    PrimeSpectrum.comap (cst (R := R) (Xc i)) (chartPt hij q) =
      PrimeSpectrum.comap (algebraMap R (Polynomial R)) q := by
  rw [cst_eq_comp hij]
  ext1
  change Ideal.comap _ (Ideal.comap _ _) = _
  rw [Ideal.comap_comap]
  congr 1
  refine RingHom.ext fun r => ?_
  simp

lemma p1Struct_basicOpenIsoSpec (i : Fin 2) (x : Proj.basicOpen (P1Grading R) (Xc i)) :
    Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i)))
        ((Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom x) =
      p1Struct R x.1 := by
  have h := basicOpen_ι_p1Struct R i
  rw [← Proj.basicOpenIsoSpec_hom (P1Grading R) (Xc i) (Xc_mem i) one_pos] at h
  have := congrArg (fun g => g x) h
  simpa only [Scheme.Hom.comp_apply] using this.symm

lemma p1Struct_awayι (i : Fin 2) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    p1Struct R (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos P) =
      PrimeSpectrum.comap (cst (R := R) (Xc i)) P := by
  have h := Proj.awayι_toSpecZero (P1Grading R) (Xc i) (Xc_mem i) one_pos
  have := congrArg (fun g => (g ≫ Spec.map (CommRingCat.ofHom (constZero (R := R)))) P) h
  simpa only [Scheme.Hom.comp_apply, ← Spec.map_comp] using this

/-- **The fibres of `ℙ¹_R → Spec R` have topological Krull dimension one.** -/
theorem p1Struct_fiber_dim (s : Spec (CommRingCat.of R)) :
    topologicalKrullDim ((p1Struct R).fiber s) = 1 := by
  set f := p1Struct R
  rw [IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo s).isHomeomorph]
  set F : Set (P1Proj R) := f ⁻¹' {s}
  set V : Fin 2 → Set F := fun i => {x | x.1 ∈ Proj.basicOpen (P1Grading R) (Xc i)}
  have hVopen : ∀ i, IsOpen (V i) := fun i =>
    (Proj.basicOpen (P1Grading R) (Xc i)).isOpen.preimage continuous_subtype_val
  have hVcov : ∀ x : F, ∃ i, x ∈ V i := by
    intro x
    have hx : x.1 ∈ (⊤ : (P1Proj R).Opens) := trivial
    rw [← iSup_U_eq_top R] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨i, hi⟩
  set G : Set (PrimeSpectrum (Polynomial R)) :=
    PrimeSpectrum.comap (algebraMap R (Polynomial R)) ⁻¹' {s}
  -- upper bound on each `V i`
  have hV : ∀ (i j : Fin 2) (hij : i ≠ j), topologicalKrullDim (V i) ≤ 1 := by
    intro i j hij
    let U := Proj.basicOpen (P1Grading R) (Xc i)
    let β := (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom
    let m : V i → U.toScheme := fun x => ⟨x.1.1, x.2⟩
    have hm : IsInducing m := by
      rw [← IsInducing.of_comp_iff (g := (Subtype.val : U → P1Proj R)) IsInducing.subtypeVal]
      exact (IsInducing.subtypeVal.comp IsInducing.subtypeVal :
        IsInducing ((Subtype.val : F → P1Proj R) ∘ (Subtype.val : V i → F)))
    let g : V i → PrimeSpectrum (Polynomial R) := fun x => chartPt' hij (β (m x))
    have hg : IsInducing g :=
      (PrimeSpectrum.homeomorphOfRingEquiv (chartEquiv (R := R) i j hij)).isInducing.comp
        (β.isOpenEmbedding.isInducing.comp hm)
    have hgG : ∀ x, g x ∈ G := by
      intro x
      change PrimeSpectrum.comap _ (chartPt' hij (β (m x))) = s
      rw [comap_C_chartPt']
      exact (p1Struct_basicOpenIsoSpec i (m x)).trans x.1.2
    have := _root_.IsInducing.topologicalKrullDim_le (hg.codRestrict hgG)
    rw [← polyFiber_dim R s]
    exact this
  -- lower bound through the chart `D₊(X₀)`
  have hlow : 1 ≤ topologicalKrullDim F := by
    let ι0 := Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos
    let g : G → P1Proj R := fun q => ι0 (chartPt zero_ne_one_fin2 q.1)
    have hg : IsInducing g :=
      ι0.isOpenEmbedding.isInducing.comp
        ((PrimeSpectrum.homeomorphOfRingEquiv
          (chartEquiv (R := R) 0 1 zero_ne_one_fin2).symm).isInducing.comp
          IsInducing.subtypeVal)
    have hgF : ∀ q, g q ∈ F := by
      intro q
      change p1Struct R (ι0 _) = s
      rw [p1Struct_awayι, comap_cst_chartPt]
      exact q.2
    have := _root_.IsInducing.topologicalKrullDim_le (hg.codRestrict hgF)
    rw [← polyFiber_dim R s]
    exact this
  refine le_antisymm ?_ hlow
  refine (ArithCoh.Projective.topologicalKrullDim_le_iSup_of_open_cover V hVopen hVcov).trans ?_
  refine iSup_le fun i => ?_
  fin_cases i
  · exact hV 0 1 zero_ne_one_fin2
  · exact hV 1 0 one_ne_zero_fin2

end ArithCoh.P1Geom
