module

public import RequestProject.SerreLambda.TwoTermGeometricHomotopy

/-! Literal composition of the three actual homotopies in a common Serre
roof, before substituting its geometric complexes and coordinate maps. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex
namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]

/-- The two strict roof squares and three genuine homotopies assemble into
trace naturality, retaining the final coordinate map. -/
def geometricTraceNaturalityAssembly
    {A A' B B' C D D' E F F' T T' : CochainComplex (ModuleCat R) ℤ}
    (g : A' ⟶ A) (v : A ⟶ B) (v' : A' ⟶ B')
    (l : B ⟶ C) (r : B' ⟶ C) (w : C ⟶ E)
    (b : B ⟶ D) (b' : B' ⟶ D') (i : D ⟶ E) (j : D' ⟶ E)
    (t : E ⟶ F) (s : D ⟶ F) (s' : D' ⟶ F') (a : F' ⟶ F)
    (e : F ⟶ T) (e' : F' ⟶ T') (d : T' ⟶ T)
    (hl : l ≫ w = b ≫ i) (hr : r ≫ w = b' ≫ j)
    (Hl : Homotopy (i ≫ t) s) (Hr : Homotopy (j ≫ t) (s' ≫ a))
    (Ht : Homotopy (g ≫ v ≫ l) (v' ≫ r)) (hc : a ≫ e = e' ≫ d) :
    Homotopy (g ≫ v ≫ b ≫ s ≫ e) (v' ≫ b' ≫ s' ≫ e' ≫ d) := by
  have H1 := (Hl.compLeft (g ≫ v ≫ b)).compRight e
  have H2 := Ht.compRight (w ≫ t ≫ e)
  have H3 := (Hr.compLeft (v' ≫ b')).compRight e
  have hl' : l ≫ w ≫ t ≫ e = b ≫ i ≫ t ≫ e := by
    simpa only [Category.assoc] using congrArg (fun u => u ≫ t ≫ e) hl
  have hr' : r ≫ w ≫ t ≫ e = b' ≫ j ≫ t ≫ e := by
    simpa only [Category.assoc] using congrArg (fun u => u ≫ t ≫ e) hr
  simp only [Category.assoc] at H1
  simp only [Category.assoc, hl', hr'] at H2
  simp only [Category.assoc, hc] at H3
  exact H1.symm.trans (H2.trans H3)

section TwoTerm
variable {P0 P1 Q0 Q1 S0 S1 T0 T1 : Type}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  {dS : S0 →ₗ[R] S1} {dT : T0 →ₗ[R] T1}

/-- Extraction of two terms preserves the actual translated naturality
homotopy; the original two component maps are retained literally. -/
def twoTermTranslatedNaturalityHomotopy (c : ℤ)
    (g : TwoTermHom dP dQ) (h : TwoTermHom dS dT)
    (t : (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dT).extend (ComplexShape.embeddingUpIntGE c))
    (t' : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dS).extend (ComplexShape.embeddingUpIntGE c))
    (H : Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap g) (ComplexShape.embeddingUpIntGE c) ≫ t)
      (t' ≫ HomologicalComplex.extendMap (twoTermCochainMap h) (ComplexShape.embeddingUpIntGE c))) :
    TwoTermHomotopy ((twoTermHomOfCochainMap (twoTermMapOfExtension c t)).comp g)
      (h.comp (twoTermHomOfCochainMap (twoTermMapOfExtension c t'))) := by
  have H' := twoTermHomotopyOfCochainHomotopy (twoTermMapOfExtension_homotopy c H)
  simpa only [twoTermMapOfExtension_comp, twoTermHomOfCochainMap_comp,
    twoTermMapOfExtension_extend] using H'
end TwoTerm
end ArithCoh.SerreLambda
