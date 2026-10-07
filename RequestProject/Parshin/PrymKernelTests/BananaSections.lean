import RequestProject.Parshin.PrymMultiNode.BoundaryCoverGraph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ArithCoh.Parshin.PrymKernelTests

section ResidueMatching
variable {K : Type*} [Field K] {n : ℕ}

/-- Ordinary twists nontrivial on both components: each component section
is represented by its n residues. The second component residues match
the negatives of the first after the specified root-gluing signs.
The geometric residue isomorphisms are not constructed in this file. -/
def bananaResidueMatching (ε : Fin n → K) :
    ((Fin n → K) × (Fin n → K)) →ₗ[K] (Fin n → K) where
  toFun s i := s.2 i + ε i * s.1 i
  map_add' s t := by
    funext i
    change (s.2 i+t.2 i)+ε i*(s.1 i+t.1 i)=
      (s.2 i+ε i*s.1 i)+(t.2 i+ε i*t.1 i)
    ring
  map_smul' c s := by
    funext i
    change c*s.2 i+ε i*(c*s.1 i)=c*(s.2 i+ε i*s.1 i)
    ring

abbrev BananaResidueSections (ε : Fin n → K) := LinearMap.ker (bananaResidueMatching ε)

theorem bananaResidueSections_iff (ε : Fin n → K)
    (s : (Fin n → K) × (Fin n → K)) :
    s ∈ BananaResidueSections ε ↔ ∀ i, s.2 i = -ε i * s.1 i := by
  constructor
  · intro hs i
    have h := congrFun hs i
    change s.2 i + ε i * s.1 i = 0 at h
    have hh := eq_neg_of_add_eq_zero_left h
    simpa using hh
  · intro hs
    funext i
    change s.2 i + ε i * s.1 i = 0
    rw [hs i]
    ring

def bananaResidueCoordinates (ε : Fin n → K) :
    (Fin n → K) ≃ₗ[K] BananaResidueSections ε where
  toFun a := ⟨(a,fun i => -ε i * a i), (bananaResidueSections_iff ε _).mpr (fun _ => rfl)⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact ((bananaResidueSections_iff ε s.val).mp s.property i).symm
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      change -ε i*(a i+b i)=(-ε i*a i)+(-ε i*b i)
      ring
  map_smul' c a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      change -ε i*(c*a i)=c*(-ε i*a i)
      ring

theorem bananaResidueSections_finrank (ε : Fin n → K) :
    Module.finrank K (BananaResidueSections ε) = n := by
  rw [← (bananaResidueCoordinates ε).finrank_eq]
  simp

/-- Products of the actual residue coordinates produce the leading
double-pole coefficients. This does not identify the remaining target
simple-pole/regular coefficients with source polynomial coordinates. -/
def bananaPrincipalProducts (s t : (Fin n → K) × (Fin n → K)) :
    (Fin n → K) × (Fin n → K) :=
  (fun i => s.1 i * t.1 i,fun i => s.2 i * t.2 i)

theorem bananaPrincipalProducts_matching (ε : Fin n → K)
    (hε : ∀ i, ε i * ε i = 1) (a b : Fin n → K) :
    bananaPrincipalProducts (bananaResidueCoordinates ε a).val
      (bananaResidueCoordinates ε b).val =
      (fun i => a i*b i,fun i => a i*b i) := by
  apply Prod.ext
  · rfl
  · funext i
    change (-ε i*a i)*(-ε i*b i)=a i*b i
    calc
      _ = (ε i*ε i)*(a i*b i) := by ring
      _ = _ := by rw [hε i,one_mul]

theorem banana_two_node_rank (ε : Fin 2 → K) :
    Module.finrank K (BananaResidueSections ε) = 2 := bananaResidueSections_finrank ε

end ResidueMatching

section OrdinaryProducts
variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

def quadraticProductMap (u v : A) : (Fin 3 → K) →ₗ[K] A where
  toFun c := c 0 • (u*u) + c 1 • (u*v) + c 2 • (v*v)
  map_add' c d := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' a c := by
    simp only [Pi.smul_apply,smul_add,smul_smul,RingHom.id_apply,smul_eq_mul]

def bananaPrincipalProjection : (Fin 3 → K) →ₗ[K] (Fin 2 → K) where
  toFun c := ![c 0,c 2]
  map_add' a c := by
    funext i; fin_cases i <;> simp [Pi.add_apply]
  map_smul' a c := by
    funext i; fin_cases i <;> simp [Pi.smul_apply,RingHom.id_apply]

theorem bananaPrincipalProjection_surjective :
    Function.Surjective (bananaPrincipalProjection : (Fin 3 → K) →ₗ[K] (Fin 2 → K)) := by
  intro a
  refine ⟨![a 0,0,a 1],?_⟩
  funext i; fin_cases i <;> simp [bananaPrincipalProjection]

/-- Leading-coefficient identities plus nonzero mixed component product
prove rank three. These hypotheses are local product-coefficient data,
not an assumed rank of the multiplication map or a Gram limit. -/
theorem quadraticProductMap_injective (u v : A) (principal : A →ₗ[K] (Fin 2 → K))
    (hu : principal (u*u) = ![1,0])
    (hm : principal (u*v) = 0)
    (hv : principal (v*v) = ![0,1]) :
    Function.Injective (quadraticProductMap (K := K) u v) := by
  have hun : u ≠ 0 := by
    intro h
    have he := congrFun hu 0
    simp [h] at he
  have hvn : v ≠ 0 := by
    intro h
    have he := congrFun hv 1
    simp [h] at he
  have huv : u*v ≠ 0 := mul_ne_zero hun hvn
  have hker : ∀ c : Fin 3 → K, quadraticProductMap u v c = 0 → c = 0 := by
    intro c hc
    have hp := congrArg principal hc
    simp only [quadraticProductMap,LinearMap.coe_mk,AddHom.coe_mk,
      map_add,map_smul,map_zero,hu,hm,hv,smul_zero,add_zero] at hp
    have h0 : c 0 = 0 := by
      have he := congrFun hp 0
      simpa using he
    have h2 : c 2 = 0 := by
      have he := congrFun hp 1
      simpa using he
    have h1 : c 1 = 0 := by
      have hh : c 1 • (u*v) = 0 := by
        simpa [quadraticProductMap,h0,h2] using hc
      exact (smul_eq_zero.mp hh).resolve_right huv
    funext i
    fin_cases i <;> simp_all
  intro c d h
  have hz : quadraticProductMap u v (c-d) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hker (c-d) hz)

theorem quadraticProductMap_range_rank (u v : A) (principal : A →ₗ[K] (Fin 2 → K))
    (hu : principal (u*u) = ![1,0])
    (hm : principal (u*v) = 0)
    (hv : principal (v*v) = ![0,1]) :
    Module.finrank K (LinearMap.range (quadraticProductMap (K := K) u v)) = 3 := by
  rw [LinearMap.finrank_range_of_inj (quadraticProductMap_injective u v principal hu hm hv)]
  simp

end OrdinaryProducts

section SupportedRamifiedProducts
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]

/- Ramified node roots have separately supported component sections.
The actual component rings force their mixed product to vanish. -/
omit [IsDomain A] [IsDomain B] in
theorem ramified_supported_mixed_product (u : A) (v : B) :
    ((u,0) : A × B) * (0,v) = 0 := by simp

def ramifiedSquareMap (u : A) (v : B) : (Fin 2 → K) →ₗ[K] (A × B) where
  toFun c := (c 0 • (u*u),c 1 • (v*v))
  map_add' c d := by simp only [Pi.add_apply,add_smul]; rfl
  map_smul' a c := by
    apply Prod.ext <;> simp [Pi.smul_apply,smul_smul,smul_eq_mul]

theorem ramifiedSquareMap_injective (u : A) (v : B) (hu : u ≠ 0) (hv : v ≠ 0) :
    Function.Injective (ramifiedSquareMap (K := K) u v) := by
  intro c d h
  have h0 : c 0 = d 0 := by
    have hh := congrArg Prod.fst h
    change c 0 • (u*u) = d 0 • (u*u) at hh
    exact (smul_left_injective K (mul_ne_zero hu hu)) hh
  have h1 : c 1 = d 1 := by
    have hh := congrArg Prod.snd h
    change c 1 • (v*v) = d 1 • (v*v) at hh
    exact (smul_left_injective K (mul_ne_zero hv hv)) hh
  funext i; fin_cases i <;> simp_all

theorem ramifiedSquareMap_range_rank (u : A) (v : B) (hu : u ≠ 0) (hv : v ≠ 0) :
    Module.finrank K (LinearMap.range (ramifiedSquareMap (K := K) u v)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (ramifiedSquareMap_injective u v hu hv)]
  simp

end SupportedRamifiedProducts

end ArithCoh.Parshin.PrymKernelTests
