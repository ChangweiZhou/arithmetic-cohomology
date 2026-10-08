import RequestProject.Parshin.FermatVojta.LocalModel
import RequestProject.Parshin.FermatVojta.Obstruction
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FermatVojta

/-- In an unramified DVR extension the base uniformizer stays a uniformizer.
Together with a unit Kummer generator this computes the actual contact order. -/
theorem scaled_generator_contact {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    (α : S) (hα : IsUnit α) {π : R}
    (hπ : Irreducible (algebraMap R S π)) (N : ℕ) :
    IsDiscreteValuationRing.addVal S (algebraMap R S (π^N)*α)=(N:ℕ∞) := by
  rw [map_pow,IsDiscreteValuationRing.addVal_mul,hπ.addVal_pow,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hα,add_zero]

section PointOrder
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S] [Finite (IsLocalRing.ResidueField R)]
  {p : ℕ} (b : Module.Basis (Fin p) R S) (α : S) (a y0 π : R)

/-- The finite arithmetic defect equals the local ramification cost for
the actual point-coordinate order, with relative-degree normalization. -/
theorem point_order_defect (N : ℕ) (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i=α^i.val) (hα : α^p=algebraMap R S a)
    (hy : y0^p=1-π^(N*p)*a) :
    normalizedOrderDefect p (Nat.card (S ⧸ (affineCoordinateOrder (R := R)
      (tameKummerPoint α a y0 π N hα hy)).toSubmodule)) =
      localRamificationCost p N (Nat.card (IsLocalRing.ResidueField R)) := by
  rw [tameKummerPoint_coordinateOrder]
  exact actual_order_defect b α a π N hπ hp hb hα
end PointOrder

section NoSaving
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S] [Finite (IsLocalRing.ResidueField R)]
  {p : ℕ} (b : Module.Basis (Fin p) R S) (α : S) (a π : R)

/-- No strict uniform local saving for this fixed power-basis model. Its
geometric existence is separate; no statement about global cancellation
or the sum of other finite and infinite places follows from this theorem. -/
theorem actual_order_no_strict_saving (hπ : Irreducible π) (hp : 2 ≤ p)
    (hb : ∀ i : Fin p, b i=α^i.val) (hα : α^p=algebraMap R S a)
    {theta : ℝ} (htheta : theta < 1) (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ normalizedOrderDefect p
      (Nat.card (S ⧸ (Algebra.adjoin R {algebraMap R S (π^N)*α}).toSubmodule)) >
      theta*localRamificationCost p N (Nat.card (IsLocalRing.ResidueField R))+C := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have hqNat : 1 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq : 1 < (q:ℝ) := by exact_mod_cast hqNat
  have hpR : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hc : 0 < ((p:ℝ)-1)*Real.log (q:ℝ) := mul_pos (by linarith) (Real.log_pos hq)
  obtain ⟨N,hN,hbad⟩ := no_strict_local_saving hc htheta C
  refine ⟨N,hN,?_⟩
  rw [actual_order_defect b α a π N hπ (by omega) hb hα]
  unfold localRamificationCost
  dsimp [q] at hbad
  nlinarith
end NoSaving
end ArithCoh.Parshin.FermatVojta
