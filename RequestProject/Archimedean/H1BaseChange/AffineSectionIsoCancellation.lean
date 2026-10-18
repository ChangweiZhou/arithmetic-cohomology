import RequestProject.Archimedean.H1BaseChange.ModuleSectionApplication
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u

/-- Cancel a sheaf isomorphism before specializing the section-module carriers. -/
theorem affineSectionIsoCancellation {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (e : M ≅ N)
    (P : ModuleCat.{u} R) (a : (moduleSpecΓFunctor (R := R)).obj M ≅ P)
    (v : P) (w : (moduleSpecΓFunctor (R := R)).obj N)
    (h : e.hom.app ⊤ (a.inv v) = w) :
    a.hom ((moduleSpecΓFunctor (R := R)).map e.inv w) = v := by
  have h0 : (moduleSpecΓFunctor (R := R)).map e.hom (a.inv v) = w := h
  have h1 := congrArg
    (fun t : (moduleSpecΓFunctor (R := R)).obj N =>
      a.hom ((moduleSpecΓFunctor (R := R)).map e.inv t)) h0.symm
  have h2 := congrArg (fun t : (moduleSpecΓFunctor (R := R)).obj M => a.hom t)
    (Iso.inv_hom_id_apply ((moduleSpecΓFunctor (R := R)).mapIso e).symm (a.inv v))
  exact (h1.trans h2).trans (Iso.inv_hom_id_apply a v)

end ArithCoh.Archimedean.H1BaseChange
