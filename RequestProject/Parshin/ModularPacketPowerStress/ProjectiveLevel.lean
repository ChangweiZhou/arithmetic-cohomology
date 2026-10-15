import RequestProject.Parshin.IntrinsicDescent.Deck.Group
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Level
structure Element where
  index : Fin 24
  deriving DecidableEq, Fintype
def table : Fin 24 → Fin 24 → Fin 24 := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],![1,15,18,21,0,9,12,11,20,3,14,17,2,8,23,4,13,22,6,10,16,5,7,19],![2,17,20,23,7,10,13,9,19,1,12,16,3,0,22,6,14,21,5,11,15,4,8,18],![3,16,19,22,8,11,14,10,18,2,13,15,1,7,21,5,12,23,4,9,17,6,0,20],![4,0,12,9,15,21,18,22,13,5,19,7,6,16,10,1,20,11,2,23,8,3,17,14],![5,8,14,11,16,22,19,23,12,6,20,0,4,17,9,3,18,10,1,21,7,2,15,13],![6,7,13,10,17,23,20,21,14,4,18,8,5,15,11,2,19,9,3,22,0,1,16,12],![7,2,3,1,6,4,5,8,0,10,11,9,13,14,12,17,15,16,20,18,19,23,21,22],![8,3,1,2,5,6,4,0,7,11,9,10,14,12,13,16,17,15,19,20,18,22,23,21],![9,20,23,17,13,7,10,19,2,12,16,1,0,22,3,21,6,14,15,5,11,18,4,8],![10,19,22,16,14,8,11,18,3,13,15,2,7,21,1,23,5,12,17,4,9,20,6,0],![11,18,21,15,12,0,9,20,1,14,17,3,8,23,2,22,4,13,16,6,10,19,5,7],![12,11,8,14,22,19,16,5,23,0,6,20,9,4,17,18,10,3,21,7,1,15,13,2],![13,9,0,12,21,18,15,4,22,7,5,19,10,6,16,20,11,1,23,8,2,17,14,3],![14,10,7,13,23,20,17,6,21,8,4,18,11,5,15,19,9,2,22,0,3,16,12,1],![15,4,6,5,1,3,2,17,16,21,23,22,18,20,19,0,8,7,12,14,13,9,11,10],![16,5,4,6,3,2,1,15,17,22,21,23,19,18,20,8,7,0,14,13,12,11,10,9],![17,6,5,4,2,1,3,16,15,23,22,21,20,19,18,7,0,8,13,12,14,10,9,11],![18,22,16,19,11,14,8,3,10,15,2,13,21,1,7,12,23,5,9,17,4,0,20,6],![19,23,17,20,10,13,7,2,9,16,1,12,22,3,0,14,21,6,11,15,5,8,18,4],![20,21,15,18,9,12,0,1,11,17,3,14,23,2,8,13,22,4,10,16,6,7,19,5],![21,13,10,7,20,17,23,14,6,18,8,4,15,11,5,9,2,19,0,3,22,12,1,16],![22,12,9,0,18,15,21,13,4,19,7,5,16,10,6,11,1,20,8,2,23,14,3,17],![23,14,11,8,19,16,22,12,5,20,0,6,17,9,4,10,3,18,7,1,21,13,2,15]]
def inverses : Fin 24 → Fin 24 := ![0,4,13,22,1,11,20,8,7,12,23,5,9,2,19,15,17,16,21,14,6,18,3,10]
def matrix : Fin 24 → Fin 4 → ZMod 3 := ![![1,0,0,1],![0,1,2,0],![0,1,2,1],![0,1,2,2],![0,2,1,0],![0,2,1,1],![0,2,1,2],![1,0,1,1],![1,0,2,1],![1,1,0,1],![1,1,1,2],![1,1,2,0],![1,2,0,1],![1,2,1,0],![1,2,2,2],![2,0,0,2],![2,0,1,2],![2,0,2,2],![2,1,0,2],![2,1,1,1],![2,1,2,0],![2,2,0,2],![2,2,1,0],![2,2,2,1]]
def multiply (m n : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  ![m 0*n 0+m 1*n 2,m 0*n 1+m 1*n 3,m 2*n 0+m 3*n 2,m 2*n 1+m 3*n 3]
theorem determinant : ∀ j, matrix j 0*matrix j 3-matrix j 1*matrix j 2=1 := by decide +kernel
theorem actual_matrix_multiplication : ∀ j k, multiply (matrix j) (matrix k)=matrix (table j k) := by decide +kernel
theorem all_SL2 : ∀ m : Fin 4 → ZMod 3, m 0*m 3-m 1*m 2=1 → ∃ j, matrix j=m := by decide +kernel
def points : Fin 4 → Fin 2 → ZMod 3 := ![![1,0],![0,1],![1,1],![2,1]]
def normalize (v : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  if v 1=0 then ![1,0] else ![v 0*(v 1)⁻¹,1]
def act (m : Fin 4 → ZMod 3) (v : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  ![m 0*v 0+m 1*v 1,m 2*v 0+m 3*v 1]
def image : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![1,0,3,2],![1,2,0,3],![1,3,2,0],![1,0,3,2],![1,3,2,0],![1,2,0,3],![2,1,3,0],![3,1,0,2],![0,2,3,1],![2,3,0,1],![3,0,2,1],![0,3,1,2],![2,0,1,3],![3,2,1,0],![0,1,2,3],![3,1,0,2],![2,1,3,0],![0,3,1,2],![3,2,1,0],![2,0,1,3],![0,2,3,1],![3,0,2,1],![2,3,0,1]]
theorem actual_projective_action : ∀ j k, normalize (act (matrix j) (points k))=points (image j k) := by decide +kernel
def permutation (g : Element) : Equiv.Perm (Fin 4) :=
  ⟨image g.index,image (inverses g.index),by rcases g with ⟨g⟩; fin_cases g <;> decide +kernel,
    by rcases g with ⟨g⟩; fin_cases g <;> decide +kernel⟩
theorem permutation_mul : ∀ g h, permutation (⟨table g.index h.index⟩:Element)=permutation g*permutation h := by decide +kernel
theorem even_action : ∀ g, Equiv.Perm.sign (permutation g)=1 := by decide +kernel
def toA4 (g : Element) : alternatingGroup (Fin 4) :=
  ⟨permutation g,Equiv.Perm.mem_alternatingGroup.mpr (even_action g)⟩
theorem projective_kernel : ∀ g, permutation g=1 ↔ g.index=0 ∨ g.index=15 := by decide +kernel
def liftDeck : ArithCoh.Parshin.IntrinsicDescent.Deck.Element → Element := fun g => ⟨(![0,1,10,9,14,3,13,8,12,2,7,11]) g.index⟩
theorem lift_action : ∀ g, toA4 (liftDeck g)=ArithCoh.Parshin.IntrinsicDescent.Deck.toA4 g := by decide +kernel
theorem onto_A4 : Function.Surjective toA4 := by
  intro p
  obtain ⟨g,hg⟩ := ArithCoh.Parshin.IntrinsicDescent.Deck.toA4_bijective.2 p
  exact ⟨liftDeck g,(lift_action g).trans hg⟩
theorem no_quadratic_character (chi : ArithCoh.Parshin.IntrinsicDescent.Deck.Element →* Multiplicative (ZMod 2)) :
    ∀ g, chi g=1 := by
  have hpow : ∀ g : ArithCoh.Parshin.IntrinsicDescent.Deck.Element, g^3=1 → chi g=1 := by
    intro g hg
    have hp := congrArg chi hg
    rw [chi.map_pow,chi.map_one] at hp
    have hx : ∀ x : Multiplicative (ZMod 2), x^3=1 → x=1 := by decide +kernel
    exact hx _ hp
  have hgen : ∀ g : ArithCoh.Parshin.IntrinsicDescent.Deck.Element,
      ∃ a b, a^3=1 ∧ b^3=1 ∧ a*b=g := by decide +kernel
  intro g
  obtain ⟨a,b,ha,hb,hab⟩ := hgen g
  rw [← hab,chi.map_mul,hpow a ha,hpow b hb,one_mul]
end ArithCoh.Parshin.ModularPacketPowerStress.Level
