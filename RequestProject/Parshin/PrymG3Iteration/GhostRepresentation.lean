import RequestProject.Parshin.PrymG3Iteration.RootOrbits
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

/-- An exchanged pair with nontrivial inverse identifications can be
trivialized to the literal swap. No identity identification is assumed. -/
def exchangeCoordinates {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) : (V × W) ≃ₗ[R] (V × V) :=
  (LinearEquiv.refl R V).prodCongr φ.symm

theorem exchange_coordinates_swap {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : V ≃ₗ[R] W) (x : V × W) :
    exchangeCoordinates φ (φ.symm x.2,φ x.1) =
      ((exchangeCoordinates φ x).2,(exchangeCoordinates φ x).1) := by
  apply Prod.ext
  · rfl
  · simp [exchangeCoordinates]

abbrev RankThreeBlock := Fin 3 → ℚ
abbrev RootPacket := RootLabel → RankThreeBlock
abbrev OrbitPacket := OrbitIndex → RankThreeBlock
abbrev PlusCoordinates := (FixedLabel → RankThreeBlock) × (PairRepresentative → RankThreeBlock)
abbrev MinusCoordinates := PairRepresentative → RankThreeBlock

def rootPacketGhost (x : RootPacket) : RootPacket := fun r => x (rootTransvection r)
def orbitPacketGhost (x : OrbitPacket) : OrbitPacket := fun i => x (orbitSwap i)

def rootPacketCoordinates : RootPacket ≃ₗ[ℚ] OrbitPacket where
  toFun x i := x (rootOrbitEquiv i)
  invFun x r := x (rootOrbitEquiv.symm r)
  left_inv x := by funext r; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rootPacketCoordinates_intertwines (x : RootPacket) :
    rootPacketCoordinates (rootPacketGhost x)=orbitPacketGhost (rootPacketCoordinates x) := by
  funext i
  exact congrArg x (transvection_orbit_swap i)

/-- The plus/minus splitting is constructed from the actual paired orbit
coordinates, rather than assuming its dimensions. -/
def ghostDiagonalization : OrbitPacket ≃ₗ[ℚ] PlusCoordinates × MinusCoordinates where
  toFun x := ((fun r => x (.inl r),fun r j => (x (.inr (r,false)) j+x (.inr (r,true)) j)/2),
    fun r j => (x (.inr (r,false)) j-x (.inr (r,true)) j)/2)
  invFun y i := match i with
    | .inl r => y.1.1 r
    | .inr (r,false) => fun j => y.1.2 r j+y.2 r j
    | .inr (r,true) => fun j => y.1.2 r j-y.2 r j
  left_inv x := by
    funext i j
    cases i with
    | inl r => rfl
    | inr r => rcases r with ⟨r,b⟩; cases b <;> dsimp <;> ring
  right_inv y := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext r j; dsimp; ring
    · funext r j; dsimp; ring
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext r j; dsimp; ring
    · funext r j; dsimp; ring
  map_smul' a x := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext r j; simp only [Pi.smul_apply,smul_eq_mul]; dsimp; ring
    · funext r j; simp only [Pi.smul_apply,smul_eq_mul]; dsimp; ring

theorem ghostDiagonalization_intertwines (x : OrbitPacket) :
    ghostDiagonalization (orbitPacketGhost x)=
      ((ghostDiagonalization x).1,-(ghostDiagonalization x).2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext r j; simp [ghostDiagonalization,orbitPacketGhost,orbitSwap,add_comm]
  · funext r j; simp [ghostDiagonalization,orbitPacketGhost,orbitSwap]; ring

theorem rootPacket_rank : Module.finrank ℚ RootPacket=189 := by
  simp [RootPacket,RankThreeBlock,Module.finrank_pi_fintype,root_label_count]

theorem plus_coordinate_rank : Module.finrank ℚ PlusCoordinates=141 := by
  simp [PlusCoordinates,RankThreeBlock,Module.finrank_prod,Module.finrank_pi_fintype,
    fixed_label_count,pair_representative_count]

theorem minus_coordinate_rank : Module.finrank ℚ MinusCoordinates=48 := by
  simp [MinusCoordinates,RankThreeBlock,Module.finrank_pi_fintype,pair_representative_count]

/-- Standard diagonal character matrix with the ranks proved above.
The representation is explicitly diagonalized, but this declaration does
not choose ordered bases of its character spaces. -/
def ghostCharacterMatrix : Matrix (Fin 141 ⊕ Fin 48) (Fin 141 ⊕ Fin 48) ℚ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

theorem ghost_determinant_trivial : ghostCharacterMatrix.det=1 := by
  norm_num [ghostCharacterMatrix,Matrix.det_diagonal,Fintype.prod_sum_type]

end ArithCoh.Parshin.PrymG3Iteration
