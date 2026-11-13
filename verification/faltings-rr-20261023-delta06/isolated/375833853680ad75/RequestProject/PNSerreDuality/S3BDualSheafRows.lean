module

public import RequestProject.PNSerreDuality.S3BDualSheafComplex

/-! The actual evaluated dual sheaf complex is the prescribed omega-valued
Hom row, through the original pairing in every resolution degree. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Projective
namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Evaluate the original sheaf complex on the actual open section module. -/
def s3bDualSheafSectionComplex (V : (space R N).Opens) :
    CochainComplex (ModuleCat Γ(space R N, V)) ℕ :=
  ((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
    (.up ℕ)).obj (s3bDualSheafComplex R N F)

/-- The original complementary-twist pairing is an isomorphism of actual
section complexes, not only a sequence of unrelated module equivalences. -/
def s3bDualSheafSectionHomRowIso (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    s3bDualSheafSectionComplex R N F V ≅ s3bAffineHomRow R N F V :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (s3bAffineHomRowTermEquiv R N F V a ha m).toModuleIso) (by
      intro m n hmn
      change m + 1 = n at hmn
      subst n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change (s3bAffineHomRow R N F V).d m (m + 1)
        (s3bAffineHomRowTermEquiv R N F V a ha m y) =
        s3bAffineHomRowTermEquiv R N F V a ha (m + 1)
          (((s3bDualSheafComplex R N F).d m (m + 1)).app V y)
      rw [s3bDualSheafComplex_d_app R N F V a ha]
      exact s3bAffineHomRowTermEquiv_d R N F V a ha m y)

/-- Every component remains exactly the original sheaf pairing. -/
theorem s3bDualSheafSectionHomRowIso_hom_f (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    (s3bDualSheafSectionHomRowIso R N F V a ha).hom.f m =
      (s3bAffineHomRowTermEquiv R N F V a ha m).toModuleIso.hom := rfl

/-- The homology of the actual evaluated sheaf complex computes the actual
omega-valued Ext group through its prescribed S3B Hom row. -/
def s3bDualSheafSectionExtEquiv (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    (s3bDualSheafSectionComplex R N F V).homology q ≃ₗ[Γ(space R N, V)]
      CategoryTheory.Abelian.Ext (ModuleCat.of Γ(space R N, V) Γ(F, V))
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  (((HomologicalComplex.homologyFunctor (ModuleCat Γ(space R N, V)) (.up ℕ) q).mapIso
    (s3bDualSheafSectionHomRowIso R N F V a ha)).toLinearEquiv).trans
    (s3bAffineHomRowExtEquiv R N F V hV a ha q)

end ArithCoh.PNSerre
