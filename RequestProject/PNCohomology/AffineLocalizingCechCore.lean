module

public import RequestProject.PNCohomology.AffineBasicCechCore
public import RequestProject.PNCohomology.LocalizingExactCore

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

attribute [local instance] modSysModule

theorem basicAcyclic_of_localizesOn {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : LocalizesOn L U) : BasicAcyclic U (modAb L) := by
  intro g κ _ _ f hfg hcov p _
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hV : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hO : ∀ I, (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I =
      X.basicOpen (g * ∏ i ∈ I, f i) := fun I => (basicOpen_mul_prod g f I).symm
  have hOU : ∀ I, (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I ≤ U :=
    fun I => inf_le_left.trans hVU
  have hOk : ∀ I k,
      (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O (insert k I) =
      (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I ⊓
        X.basicOpen (f k) := by
    intro I k
    simp only [stdSys_O]
    rw [inf_insert]
    ac_rfl
  let fV : κ → Γ(X, X.basicOpen g) := fun k => resO hVU (f k)
  have hspan : Ideal.span (Set.range fV) = ⊤ := by
    rw [← hV.iSup_basicOpen_eq_self_iff]
    rw [iSup_range' (fun a : Γ(X, X.basicOpen g) => X.basicOpen a) fV]
    have e : ∀ k, X.basicOpen (fV k) = X.basicOpen (f k) := fun k => by
      change X.basicOpen (X.presheaf.map (homOfLE hVU).op (f k)) = _
      rw [Scheme.basicOpen_res]
      exact inf_eq_right.2 (hfg k)
    simp only [e]
    exact le_antisymm (iSup_le hfg) hcov
  have hExt : ∀ (I : Finset κ) (k : κ)
      (x : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M (insert k I)),
      ∃ (n : ℕ) (y : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M I),
      (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).ρ (subset_insert k I) y =
        fV k ^ n • x := by
    intro I k x
    have hloc := (hL _ (hOU I) ⟨_, hO I⟩ (f k)).1
    obtain ⟨n, y, hy⟩ := hloc (resL L (hOk I k).ge x)
    refine ⟨n, y, ?_⟩
    change resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
          (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y =
      resO (stdSys_le_left (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))
        (insert k I)) (fV k ^ n) • x
    have e1 : resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
          (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y =
        resL L (hOk I k).le (resL L inf_le_left y) := by rw [resL_resL]
    rw [e1, hy, resL_smul, resL_resL, resL_refl, map_pow, map_pow, resO_resO, resO_resO]
  have hTors : ∀ (I : Finset κ) (k : κ)
      (y : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M I),
      (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).ρ (subset_insert k I) y = 0 →
      ∃ n : ℕ, fV k ^ n • y = 0 := by
    intro I k y hy
    have hloc := (hL _ (hOU I) ⟨_, hO I⟩ (f k)).2
    have hy' : resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
        (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y = 0 := hy
    obtain ⟨n, hn⟩ := hloc y (by
      have e1 : resL L (inf_le_left : (stdSys (X := X.toTopCat) (X.basicOpen g)
            (fun k => X.basicOpen (f k))).O I ⊓ X.basicOpen (f k) ≤ _) y =
          resL L (hOk I k).ge (resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
            (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y) := by rw [resL_resL]
      rw [e1, hy', map_zero])
    refine ⟨n, ?_⟩
    change resO (stdSys_le_left (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k)) I)
      (fV k ^ n) • y = 0
    rw [map_pow, resO_resO]
    exact hn
  exact System.exactAt_of_localizing (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k)))
    fV hspan hExt hTors p

end ArithCoh.AffineAcyclic
