module

public import RequestProject.Projective.QcohAffineVanishing
public import RequestProject.SheafCohomology.P1SheafCohomology
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Round 4E: `H¹(Spec R, M~) = 0` for every `R`-module `M`

`tilde_localizesOn`: the sheaf `M~` on `Spec R` (Mathlib's `tilde M`) has the localization
property on `Spec R`; hence (`tilde_H1_subsingleton`) its first derived-functor cohomology over
`Spec R` vanishes, for **every** `R`-module `M` (no finiteness).

Ingredients from Mathlib: `Γ(D(f), M~)` is the localization `M_f`
(`IsLocalizedModule (.powers f) (tilde.toOpen M (basicOpen f))`), `Γ(Spec R, M~) ≅ M`
(`tilde.isoTop`), and `D(f) = basicOpen f` (`basicOpen_eq_of_affine'`).
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The `R`-module structure on sections of `M~` is multiplication by the image of `r` in
`Γ(Spec R, 𝒪)`. -/
lemma tilde_smul_eq (W : (Spec R).Opens) (r : R) (s : Γ(tilde M, W)) :
    (show Γ(tilde M, W) from
      (r • (show (modulesSpecToSheaf.obj (tilde M)).presheaf.obj (op W) from s))) =
      resO (le_top : W ≤ ⊤) ((Scheme.ΓSpecIso R).inv r) • s := rfl

lemma tilde_toOpen_res (W : (Spec R).Opens) (m : M) :
    resL (tilde M) (le_top : W ≤ ⊤) ((tilde.toOpen M ⊤).hom m) = (tilde.toOpen M W).hom m := by
  have := congrArg (fun φ => φ.hom m) (tilde.toOpen_res M ⊤ W (homOfLE le_top))
  exact this

lemma tilde_toOpen_smul (W : (Spec R).Opens) (r : R) (m : M) :
    (show Γ(tilde M, W) from (tilde.toOpen M W).hom (r • m)) =
      resO (le_top : W ≤ ⊤) ((Scheme.ΓSpecIso R).inv r) •
        (show Γ(tilde M, W) from (tilde.toOpen M W).hom m) :=
  (tilde.toOpen M W).hom.map_smul r m

/-- Sections over `D(f₀)` extend to global sections after multiplication by a power of `f₀`. -/
lemma tilde_extend (f₀ : R) (x : Γ(tilde M, PrimeSpectrum.basicOpen f₀)) :
    ∃ (n : ℕ) (m : Γ(tilde M, ⊤)),
      resO (le_top : (PrimeSpectrum.basicOpen f₀ : (Spec R).Opens) ≤ ⊤)
          ((Scheme.ΓSpecIso R).inv f₀) ^ n • x =
        resL (tilde M) (le_top : (PrimeSpectrum.basicOpen f₀ : (Spec R).Opens) ≤ ⊤) m := by
  obtain ⟨⟨m₀, ⟨_, n, rfl⟩⟩, hx⟩ :=
    IsLocalizedModule.surj (.powers f₀) (tilde.toOpen M (PrimeSpectrum.basicOpen f₀)).hom x
  refine ⟨n, (tilde.toOpen M ⊤).hom m₀, ?_⟩
  rw [tilde_toOpen_res, ← hx, Submonoid.smul_def]
  change _ = resO (le_top : (PrimeSpectrum.basicOpen f₀ : (Spec R).Opens) ≤ ⊤)
    ((Scheme.ΓSpecIso R).inv (f₀ ^ n)) • x
  rw [map_pow, map_pow]

/-- A global section vanishing on `D(f₀)` is killed by a power of `f₀`. -/
lemma tilde_torsion (f₀ : R) (m : Γ(tilde M, ⊤))
    (hm : resL (tilde M) (le_top : (PrimeSpectrum.basicOpen f₀ : (Spec R).Opens) ≤ ⊤) m = 0) :
    ∃ n : ℕ, (Scheme.ΓSpecIso R).inv f₀ ^ n • m = 0 := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, (tilde.toOpen M ⊤).hom m₀ = m :=
    ⟨(tilde.isoTop M).inv.hom m, by
      change ((tilde.isoTop M).inv ≫ (tilde.isoTop M).hom).hom m = m
      rw [Iso.inv_hom_id]; rfl⟩
  rw [tilde_toOpen_res] at hm
  obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := .powers f₀)
    (f := (tilde.toOpen M (PrimeSpectrum.basicOpen f₀)).hom) (hm.trans (map_zero _).symm)
  refine ⟨n, ?_⟩
  have h1 : (tilde.toOpen M ⊤).hom ((f₀ ^ n) • m₀) = 0 := by
    have : (f₀ ^ n) • m₀ = 0 := by simpa [Submonoid.smul_def] using hc
    rw [this, map_zero]
  have h2 := tilde_toOpen_smul M ⊤ (f₀ ^ n) m₀
  rw [resO_refl, map_pow] at h2
  exact h2.symm.trans h1

lemma tilde_extend' (f : Γ(Spec R, ⊤)) (W : (Spec R).Opens) (hW : W = (Spec R).basicOpen f)
    (x : Γ(tilde M, W)) :
    ∃ (n : ℕ) (m : Γ(tilde M, ⊤)),
      resO (le_top : W ≤ ⊤) f ^ n • x = resL (tilde M) (le_top : W ≤ ⊤) m := by
  have hW' : W = PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso R).hom f) :=
    hW.trans (basicOpen_eq_of_affine' f)
  subst hW'
  obtain ⟨n, m, h⟩ := tilde_extend M _ x
  refine ⟨n, m, ?_⟩
  rwa [Iso.hom_inv_id_apply] at h

lemma tilde_torsion' (f : Γ(Spec R, ⊤)) (W : (Spec R).Opens) (hW : W = (Spec R).basicOpen f)
    (m : Γ(tilde M, ⊤)) (hm : resL (tilde M) (le_top : W ≤ ⊤) m = 0) :
    ∃ n : ℕ, f ^ n • m = 0 := by
  have hW' : W = PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso R).hom f) :=
    hW.trans (basicOpen_eq_of_affine' f)
  subst hW'
  obtain ⟨n, h⟩ := tilde_torsion M _ m hm
  refine ⟨n, ?_⟩
  rwa [Iso.hom_inv_id_apply] at h

/-- **`M~` is quasi-coherent in the localization sense on `Spec R`**, for every `R`-module `M`. -/
theorem tilde_localizesOn : LocalizesOn (tilde M) ⊤ := by
  intro V hVU ⟨g, hg⟩ h
  subst hg
  have hW : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h = (Spec R).basicOpen (g * h) :=
    (Scheme.basicOpen_mul _ _ _).symm
  have hu : IsUnit (resO ((Spec R).basicOpen_le g) g) :=
    RingedSpace.isUnit_res_basicOpen (Spec R).toRingedSpace g
  obtain ⟨v, hv⟩ : ∃ v, v * resO ((Spec R).basicOpen_le g) g = 1 :=
    ⟨↑hu.unit⁻¹, hu.val_inv_mul⟩
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, m, hnm⟩ := tilde_extend' M (g * h) _ hW x
    refine ⟨n, v ^ n • resL (tilde M) ((Spec R).basicOpen_le g) m, ?_⟩
    have key : resO (inf_le_left : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ _) v *
        resO (le_top : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ ⊤) (g * h) =
        resO (inf_le_left.trans hVU : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ ⊤) h := by
      have e : resO (inf_le_left : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ _)
          (v * resO ((Spec R).basicOpen_le g) g) = 1 := by rw [hv, map_one]
      rw [map_mul, resO_resO] at e
      rw [map_mul, ← mul_assoc, e, one_mul]
    rw [resL_smul, resL_resL, map_pow, ← hnm, smul_smul, ← mul_pow, key]
  · obtain ⟨a, m, ham⟩ := tilde_extend' M g ((Spec R).basicOpen g) rfl y
    have hm0 : resL (tilde M) (le_top : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ ⊤) m = 0 := by
      have := congrArg (resL (tilde M)
        (inf_le_left : (Spec R).basicOpen g ⊓ (Spec R).basicOpen h ≤ _)) ham
      rw [resL_resL, resL_smul, hy, smul_zero] at this
      exact this.symm
    obtain ⟨b, hb⟩ := tilde_torsion' M (g * h) _ hW m hm0
    refine ⟨b, ?_⟩
    have hb' := congrArg (resL (tilde M) ((Spec R).basicOpen_le g)) hb
    rw [resL_smul, map_zero, map_pow, ← ham, smul_smul, map_mul] at hb'
    have hring : resO hVU h ^ b = v ^ (a + b) *
        ((resO ((Spec R).basicOpen_le g) g * resO ((Spec R).basicOpen_le g) h) ^ b *
          resO (le_top : (Spec R).basicOpen g ≤ ⊤) g ^ a) := by
      rw [show v ^ (a + b) *
          ((resO ((Spec R).basicOpen_le g) g * resO ((Spec R).basicOpen_le g) h) ^ b *
            resO (le_top : (Spec R).basicOpen g ≤ ⊤) g ^ a) =
          (v * resO ((Spec R).basicOpen_le g) g) ^ (a + b) * resO ((Spec R).basicOpen_le g) h ^ b
          by ring, hv, one_pow, one_mul]
    rw [hring, mul_smul, hb', smul_zero]

/-- **`H¹(Spec R, M~) = 0`** for every `R`-module `M` (Mathlib's derived-functor sheaf cohomology
of the abelian sheaf underlying `M~`). -/
theorem tilde_H1_subsingleton : Subsingleton ((modAb (tilde M)).H' 1 ⊤) :=
  H1_subsingleton_of_localizesOn (X := Spec R) (L := tilde M) (U := ⊤)
    (isAffineOpen_top (Spec R)) (tilde_localizesOn M)

end ArithCoh.Projective

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

/-- **(C5) for quasi-coherent modules.**  For any `𝒪_X`-module `L` with the localization property
on every member of a finite affine cover `𝔘` (no triviality, no finiteness), Čech `Ȟ¹(𝔘, L)`
computes the derived-functor `H¹(X, L)`.  This generalises the Round-4C `cover_cechH1_equiv`
(line bundles trivialised on `𝔘`). -/
def cover_cechH1_equiv_of_localizesOn {X : Scheme.{u}} {L : X.Modules} (𝔘 : FiniteAffineCover X)
    (hL : ∀ i, LocalizesOn L (𝔘.U i)) :
    CechH1 (X := X.toTopCat) (modAb L) 𝔘.U ≃+ (modAb L).H' 1 ⊤ :=
  cechH1_equiv_sheafH1 (X := X.toTopCat) (F := modAb L) (W := 𝔘.U) 𝔘.le_top' 𝔘.top_le
    (fun i => H1_subsingleton_of_localizesOn (X := X) (L := L) (U := 𝔘.U i)
      (𝔘.isAffine i) (hL i))

end ArithCoh.Projective
