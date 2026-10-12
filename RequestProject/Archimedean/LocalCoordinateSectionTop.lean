import RequestProject.Archimedean.OriginalLocalCoordinateSection

/-! A component equality for arbitrary module morphisms passes to the top
open after its two open indices and inclusion proofs are identified. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {X Y T Z : Scheme.{u}} (i : X ⟶ Y) (g : T ⟶ X)
  (f : T ⟶ Z) (j : Z ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion j]
  (M : Y.Modules) (L : X.Modules) (N : Z.Modules) (B P : T.Modules)
  (η : M ⟶ (Scheme.Modules.pushforward i).obj L)
  (ηf : N ⟶ (Scheme.Modules.pushforward f).obj B)
  (e : M.restrict j ⟶ N) (a : B ⟶ P) (χ : L.restrict g ⟶ P)
  (U : Y.Opens) (s : Γ(M, U))
  (hg : g ''ᵁ ⊤ ≤ i ⁻¹ᵁ U) (hj : j ''ᵁ ⊤ ≤ U)

theorem localCoordinateSection_top_reduce
    (V : Z.Opens) (W : T.Opens) (hV : V = ⊤) (hW : W = ⊤)
    (hJV : j ''ᵁ V ≤ U) (hGW : g ''ᵁ W ≤ i ⁻¹ᵁ U)
    (hVW : f ⁻¹ᵁ V = W)
    (hv : P.presheaf.map (eqToHom hVW).op
        (χ.app W (L.presheaf.map (homOfLE hGW).op (η.app U s))) =
      a.app (f ⁻¹ᵁ V)
        (ηf.app V (e.app V (M.presheaf.map (homOfLE hJV).op s)))) :
    χ.app ⊤ (L.presheaf.map (homOfLE hg).op (η.app U s)) =
      a.app ⊤ (ηf.app ⊤ (e.app ⊤ (M.presheaf.map (homOfLE hj).op s))) := by
  subst V
  subst W
  simpa only [Scheme.Hom.preimage_top, eqToHom_refl, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using hv

end ArithCoh.Archimedean
