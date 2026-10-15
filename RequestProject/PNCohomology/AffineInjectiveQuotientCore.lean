module

public import RequestProject.PNCohomology.AffineInjectiveSectionsCore
public import RequestProject.PNCohomology.InjectiveCechExactCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

variable {X : Scheme.{u}}

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})}

theorem basicAcyclic_quotient {U : X.Opens} (hU : IsAffineOpen U) (hS : S.ShortExact)
    [Injective S.X₂] (hG : BasicAcyclic U S.X₁) : BasicAcyclic U S.X₃ := by
  classical
  intro g κ _ _ f hfg hcov p hp c hc hdc
  let O := stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))
  have hsurj : ∀ J, Function.Surjective (S.g.val.app (op (O.O J))) := by
    intro J
    have hJ : O.O J = X.basicOpen (g * ∏ i ∈ J, f i) := (basicOpen_mul_prod g f J).symm
    rw [hJ]
    exact sections_surjective_of_basicAcyclic hU hS hG _
  choose ch0 hch0 using fun J => hsurj J (c J)
  let ch : (sys S.X₂ O).Cochain := fun J => if J.card = p + 1 then ch0 J else 0
  have hchc : (sys S.X₂ O).Conc (p + 1) ch := fun J hJ => by simp [ch, hJ]
  have hgch : mapCochain S.g O ch = c := by
    funext J
    by_cases hJ : J.card = p + 1
    · simp [mapCochain, ch, hJ, hch0]
    · simp [mapCochain, ch, hJ, hc J hJ]
  have hgd : mapCochain S.g O ((sys S.X₂ O).d ch) = 0 := by
    rw [← d_mapCochain, hgch, hdc]
  choose e0 he0 using fun J => sections_exact hS _ _ (congrFun hgd J)
  let e : (sys S.X₁ O).Cochain := fun J => if J.card = p + 2 then e0 J else 0
  have hec : (sys S.X₁ O).Conc (p + 1 + 1) e := fun J hJ => by simp [e, hJ]
  have hfe : mapCochain S.f O e = (sys S.X₂ O).d ch := by
    funext J
    by_cases hJ : J.card = p + 2
    · simp [mapCochain, e, hJ, he0]
    · simp only [mapCochain, e, hJ, if_false, map_zero]
      exact (System.Conc.d hchc J hJ).symm
  have hde : (sys S.X₁ O).d e = 0 := by
    funext J
    apply sections_f_injective hS
    have := congrFun (d_mapCochain S.f O e) J
    rw [hfe, System.d_d] at this
    rw [Pi.zero_apply, map_zero]
    exact this.symm
  obtain ⟨b, hbc, hdb⟩ := hG g κ f hfg hcov (p + 1) (by omega) e hec hde
  have hdb' : (sys S.X₁ O).d b = e := hdb
  let a0 := ch - mapCochain S.f O b
  have ha0c : (sys S.X₂ O).Conc (p + 1) a0 := hchc.sub (Conc.mapCochain hbc)
  have hda0 : (sys S.X₂ O).d a0 = 0 := by
    simp only [a0, map_sub, d_mapCochain, hdb', hfe, sub_self]
  obtain ⟨a, hac, hda⟩ := injective_exactAt S.X₂ O p a0 ha0c hda0
  refine ⟨mapCochain S.g O a, Conc.mapCochain hac, ?_⟩
  rw [d_mapCochain, hda]
  funext J
  have h1 : (S.g.val.app (op (O.O J))) (a0 J) = c J := by
    simp only [a0, Pi.sub_apply, mapCochain, map_sub]
    rw [sections_g_f, sub_zero]
    exact congrFun hgch J
  exact h1

end ArithCoh.AffineAcyclic
