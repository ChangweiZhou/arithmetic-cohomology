module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPotentialForm

/-! # Full unbounded spin Laplacian equals the free Laplacian plus the actual potential

Both domain inclusions follow from the produced closed-form identity and the actual
Hilbert adjoint. Matching the original smooth symbols is not used as a domain premise.
-/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "A" => closedFactor ℓ k hℓ
local notation "D" => closedFactor ℓ 0 hℓ
local notation "L" => closedRadialLaplacian ℓ k hℓ
local notation "L₀" => closedRadialLaplacian ℓ 0 hℓ
local notation "V" => radialPotentialMultiplier ℓ k hℓ

theorem spinLaplacian_free_domain_action (u : (L).domain) :
    ∃ hu : (u : RadialL2) ∈ (L₀).domain,
      L₀ ⟨(u : RadialL2), hu⟩ = L u - V (u : RadialL2) := by
  obtain ⟨hu, hd, he⟩ := closedRadialLaplacian_factorization ℓ k hℓ u
  let ua : (A).domain := ⟨(u : RadialL2), hu⟩
  let uf : (D).domain := ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mp hu⟩
  have hpair (v : (D).domain) : ⟪L u - V (u : RadialL2), (v : RadialL2)⟫_ℂ =
      ⟪D uf, D v⟫_ℂ := by
    let va : (A).domain := ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr v.property⟩
    have ha := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
      ⟨A ua, hd⟩ va
    rw [he] at ha
    have hf : ⟪A ua, A va⟫_ℂ = ⟪D uf, D v⟫_ℂ + ⟪V (u : RadialL2), (v : RadialL2)⟫_ℂ :=
      radialPotential_form_onDomain ℓ k hℓ uf v
    rw [inner_sub_left, ha, hf, add_sub_cancel_right]
  have hdf : D uf ∈ (D).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists («T» := D) _ ⟨L u - V (u : RadialL2), hpair⟩
  have haf : (D).adjoint ⟨D uf, hdf⟩ = L u - V (u : RadialL2) :=
    LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ 0 hℓ) _ hpair
  obtain ⟨huf, hLf⟩ := factor_composite_mem_laplacianDomain ℓ 0 hℓ uf hdf
  exact ⟨huf, hLf.trans haf⟩

theorem freeLaplacian_spin_domain_action (u : (L₀).domain) :
    ∃ hu : (u : RadialL2) ∈ (L).domain,
      L ⟨(u : RadialL2), hu⟩ = L₀ u + V (u : RadialL2) := by
  obtain ⟨hu, hd, he⟩ := closedRadialLaplacian_factorization ℓ 0 hℓ u
  let uf : (D).domain := ⟨(u : RadialL2), hu⟩
  let ua : (A).domain := ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr hu⟩
  have hpair (v : (A).domain) : ⟪L₀ u + V (u : RadialL2), (v : RadialL2)⟫_ℂ =
      ⟪A ua, A v⟫_ℂ := by
    let vf : (D).domain := ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mp v.property⟩
    have hf := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ 0 hℓ)
      ⟨D uf, hd⟩ vf
    rw [he] at hf
    have ha : ⟪A ua, A v⟫_ℂ = ⟪D uf, D vf⟫_ℂ + ⟪V (u : RadialL2), (v : RadialL2)⟫_ℂ :=
      radialPotential_form_onDomain ℓ k hℓ uf vf
    rw [inner_add_left, hf, ha]
  have hda : A ua ∈ (A).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists («T» := A) _ ⟨L₀ u + V (u : RadialL2), hpair⟩
  have haa : (A).adjoint ⟨A ua, hda⟩ = L₀ u + V (u : RadialL2) :=
    LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ k hℓ) _ hpair
  obtain ⟨hua, hLa⟩ := factor_composite_mem_laplacianDomain ℓ k hℓ ua hda
  exact ⟨hua, hLa.trans haa⟩

/-- The whole unbounded domains agree. -/
theorem spinLaplacian_domain_iff_free (u : RadialL2) :
    u ∈ (L).domain ↔ u ∈ (L₀).domain := by
  constructor
  · intro hu
    exact (spinLaplacian_free_domain_action ℓ k hℓ ⟨u, hu⟩).choose
  · intro hu
    exact (freeLaplacian_spin_domain_action ℓ k hℓ ⟨u, hu⟩).choose

/-- The SAME original closed radial operator is the bounded-potential perturbation
of the free radial Laplacian, on the actual full domain. -/
theorem spinLaplacian_action_free (u : (L).domain) :
    L u = L₀ ⟨(u : RadialL2), (spinLaplacian_domain_iff_free ℓ k hℓ _).mp u.property⟩ +
      V (u : RadialL2) := by
  obtain ⟨hu, he⟩ := spinLaplacian_free_domain_action ℓ k hℓ u
  exact sub_eq_iff_eq_add.mp he.symm

end ArithCoh.Jorgenson.Degeneration.Spin
