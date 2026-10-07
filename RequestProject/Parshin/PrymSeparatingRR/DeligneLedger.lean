import RequestProject.Parshin.PrymSeparatingRR.IntegralClass
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymSeparatingRR

/-- An extending square trivialization kills the sixth pairing power in any
abelian group; no division by two or loss of torsion is used. -/
theorem sixth_pairing_trivial {G : Type*} [AddCommGroup G] (p : G)
    (hsquare : 2 • p = 0) : 6 • p = 0 := by
  calc
    6 • p = 3 • (2 • p) := by simp [smul_smul]
    _ = 0 := by rw [hsquare, smul_zero]

/-- Specializes the supplied integral rank-one DRR classes to an ordinary root.
Bimultiplicativity and square trivialization still need actual geometric producers. -/
theorem root_drr_class {G : Type*} [AddCommGroup G]
    (ordinary root boundary pairing rootPairing normalization : G)
    (h₁ : 12 • ordinary = boundary+pairing+normalization)
    (hroot : 12 • root = boundary+pairing+6 • rootPairing+normalization)
    (hsquare : 2 • rootPairing = 0) : 12 • root = 12 • ordinary := by
  rw [sixth_pairing_trivial rootPairing hsquare, add_zero] at hroot
  exact hroot.trans h₁.symm

/-- The bicanonical DRR specialization retains the fixed normalization line.
It can only be removed after its actual trivialization, or bounded in metric. -/
theorem target_drr_class {G : Type*} [AddCommGroup G]
    (ordinary target boundary pairing normalization : G)
    (h₁ : 12 • ordinary = boundary+pairing+normalization)
    (h₂ : 12 • target = boundary+13 • pairing+normalization) :
    12 • target = 156 • ordinary-12 • boundary-12 • normalization := by
  calc
    _ = boundary+13 • pairing+normalization := h₂
    _ = 13 • (12 • ordinary)-12 • boundary-12 • normalization := by
      rw [h₁]; simp only [smul_add]; abel
    _ = _ := by simp [smul_smul]

/-- Trivial normalization gives the integral comparison used by the packet
consumer. This remains class algebra, not an extending metrized isomorphism. -/
theorem target_drr_trivial_normalization {G : Type*} [AddCommGroup G]
    (ordinary target boundary pairing : G)
    (h₁ : 12 • ordinary = boundary+pairing)
    (h₂ : 12 • target = boundary+13 • pairing) :
    12 • target = 156 • ordinary-12 • boundary := by
  simpa using target_drr_class ordinary target boundary pairing 0
    (by simpa using h₁) (by simpa using h₂)

end ArithCoh.Parshin.PrymSeparatingRR
