import RequestProject.Mumford.NodeCotangentDefect

/-! The toric differential bridge in the actual hypersurface adjunction module.
No identification with a global stable family's dualizing sheaf is asserted. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open Mumford KaehlerDifferential
open scoped TensorProduct
variable {R : Type*} [CommRing R] {s : R}

local instance nodeSelfAction : MulAction (NodeRing R s) (NodeRing R s) := Monoid.toMulAction (NodeRing R s)
local instance nodeSelfModule : Module (NodeRing R s) (NodeRing R s) := Semiring.toModule
local instance nodeSelfComm : SMulCommClass (NodeRing R s) (NodeRing R s) (NodeRing R s) :=
  smulCommClass_self (NodeRing R s) (NodeRing R s)
local instance nodeOmegaAction : SMul (NodeRing R s) (NodeOmega R s) := LinearMap.instSMul

abbrev ToricNode := NodeRing R s
abbrev ToricOmega := NodeOmega R s

def toricZ : ToricNode (R:=R) (s:=s) := nodeX R s^3
def toricQ : ToricNode (R:=R) (s:=s) := nodeY R s^3
def toricY (g : (ToricNode (R:=R) (s:=s))ˣ) : ToricNode (R:=R) (s:=s) :=
  (g:NodeRing R s)*nodeX R s^2

theorem node_cover_equations (g : (NodeRing R s)ˣ) :
    toricZ (R:=R) (s:=s)*toricQ (R:=R) (s:=s)=algebraMap R (NodeRing R s) (s^3) ∧
    toricY (R:=R) (s:=s) g^3=toricZ (R:=R) (s:=s)^2*(g:NodeRing R s)^3 := by
  constructor
  · unfold toricZ toricQ
    rw [←mul_pow,nodeX_mul_nodeY,map_pow]
  · unfold toricY toricZ
    ring

/-- The coefficient of dz is computed by the actual canonical cotangent map. -/
theorem canonical_dz (hs : ∀ r : R, s*r=0 → r=0) :
    nodeOmegaEquiv hs (nodeCanonicalMap R s (D R (NodeRing R s) (toricZ (R:=R) (s:=s))))=
      3*toricZ (R:=R) (s:=s) := by
  simp [toricZ,Derivation.leibniz_pow,nodeOmegaEquiv_canonical_dx,smul_eq_mul]
  ring

def toricHodgeCoefficients (g : (NodeRing R s)ˣ) : Fin 3 → NodeRing R s :=
  ![3*(↑(g⁻¹):NodeRing R s)^2*nodeY R s,
    3*(↑(g⁻¹):NodeRing R s)^2*nodeX R s^2,
    3*(↑(g⁻¹):NodeRing R s)*nodeX R s]

def toricHodgeSections (hs : ∀ r : R, s*r=0 → r=0) (g : (NodeRing R s)ˣ)
    (i : Fin 3) : NodeOmega R s := (nodeOmegaEquiv hs).symm (toricHodgeCoefficients g i)

/-- Cleared denominators certify these are lifts of the displayed rational forms
in the adjunction module, including when s is not a unit. -/
theorem hodge_canonical_identities (hs : ∀ r : R, s*r=0 → r=0) (g : (NodeRing R s)ˣ) :
    toricY (R:=R) (s:=s) g^2 • toricHodgeSections hs g 0 =
      algebraMap R (NodeRing R s) s • nodeCanonicalMap R s (D R (NodeRing R s) (toricZ (R:=R) (s:=s))) ∧
    toricY (R:=R) (s:=s) g^2 • toricHodgeSections hs g 1 =
      (toricZ (R:=R) (s:=s)) • nodeCanonicalMap R s (D R (NodeRing R s) (toricZ (R:=R) (s:=s))) ∧
    toricY (R:=R) (s:=s) g • toricHodgeSections hs g 2 =
      nodeCanonicalMap R s (D R (NodeRing R s) (toricZ (R:=R) (s:=s))) := by
  have hg : (g:NodeRing R s)*(↑(g⁻¹):NodeRing R s)=1 := g.val_inv
  have huv := nodeX_mul_nodeY R s
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (nodeOmegaEquiv hs).injective
    simp only [LinearEquiv.map_smul,toricHodgeSections,LinearEquiv.apply_symm_apply,
      canonical_dz,smul_eq_mul]
  · change ((g:NodeRing R s)*nodeX R s^2)^2 *
      (3*(↑(g⁻¹):NodeRing R s)^2*nodeY R s)=algebraMap R _ s*(3*nodeX R s^3)
    calc
      _=3*((g:NodeRing R s)*(↑(g⁻¹):NodeRing R s))^2*
        (nodeX R s*nodeY R s)*nodeX R s^3 := by ring
      _=_ := by rw [hg,huv];ring
  · change ((g:NodeRing R s)*nodeX R s^2)^2 *
      (3*(↑(g⁻¹):NodeRing R s)^2*nodeX R s^2)=nodeX R s^3*(3*nodeX R s^3)
    calc
      _=3*((g:NodeRing R s)*(↑(g⁻¹):NodeRing R s))^2*nodeX R s^6 := by ring
      _=_ := by rw [hg];ring
  · change ((g:NodeRing R s)*nodeX R s^2)*
      (3*(↑(g⁻¹):NodeRing R s)*nodeX R s)=3*nodeX R s^3
    calc
      _=3*((g:NodeRing R s)*(↑(g⁻¹):NodeRing R s))*nodeX R s^3 := by ring
      _=_ := by rw [hg];ring

abbrev ToricOmegaSquare := NodeOmega R s ⊗[NodeRing R s] NodeOmega R s

def omegaSquareFrame (hs : ∀ r : R, s*r=0 → r=0) :
    ToricOmegaSquare (R:=R) (s:=s) ≃ₗ[NodeRing R s] NodeRing R s :=
  (TensorProduct.congr (nodeOmegaEquiv hs) (nodeOmegaEquiv hs)).trans
    (TensorProduct.lid (NodeRing R s) (NodeRing R s))

lemma omegaSquareFrame_tmul (hs : ∀ r : R, s*r=0 → r=0) (a b : NodeOmega R s) :
    omegaSquareFrame hs (a ⊗ₜ b)=nodeOmegaEquiv hs a*nodeOmegaEquiv hs b := by
  simp [omegaSquareFrame,smul_eq_mul]

def dividedCoefficients (g : (NodeRing R s)ˣ) : Fin 2 → NodeRing R s :=
  ![9*(↑(g⁻¹):NodeRing R s)^4*nodeX R s,9*(↑(g⁻¹):NodeRing R s)^3]
def dividedSections (hs : ∀ r : R, s*r=0 → r=0) (g : (NodeRing R s)ˣ)
    (i : Fin 2) : ToricOmegaSquare (R:=R) (s:=s) :=
  (omegaSquareFrame hs).symm (dividedCoefficients g i)

/-- Actual divisibility in the tensor square of the adjunction module. -/
theorem divided_products (hs : ∀ r : R, s*r=0 → r=0) (g : (NodeRing R s)ˣ) :
    toricHodgeSections hs g 0 ⊗ₜ toricHodgeSections hs g 1 =
      algebraMap R (NodeRing R s) s • dividedSections hs g 0 ∧
    toricHodgeSections hs g 0 ⊗ₜ toricHodgeSections hs g 2 =
      algebraMap R (NodeRing R s) s • dividedSections hs g 1 := by
  have huv := nodeX_mul_nodeY R s
  constructor
  all_goals
    apply (omegaSquareFrame hs).injective
    simp only [omegaSquareFrame_tmul,toricHodgeSections,LinearEquiv.apply_symm_apply,
      LinearEquiv.map_smul,dividedSections,smul_eq_mul]
  · change (3*(↑(g⁻¹):NodeRing R s)^2*nodeY R s)*
      (3*(↑(g⁻¹):NodeRing R s)^2*nodeX R s^2)=
      algebraMap R _ s*(9*(↑(g⁻¹):NodeRing R s)^4*nodeX R s)
    calc
      _=9*(↑(g⁻¹):NodeRing R s)^4*(nodeX R s*nodeY R s)*nodeX R s := by ring
      _=_ := by rw [huv];ring
  · change (3*(↑(g⁻¹):NodeRing R s)^2*nodeY R s)*
      (3*(↑(g⁻¹):NodeRing R s)*nodeX R s)=
      algebraMap R _ s*(9*(↑(g⁻¹):NodeRing R s)^3)
    calc
      _=9*(↑(g⁻¹):NodeRing R s)^3*(nodeX R s*nodeY R s) := by ring
      _=_ := by rw [huv];ring

/-- The double-pole coefficient is a unit in tame characteristic. -/
theorem divided_matching_unit (g : (NodeRing R s)ˣ) (hthree : IsUnit (3:NodeRing R s)) :
    IsUnit (dividedCoefficients g 1) := by
  change IsUnit (9*(↑(g⁻¹):NodeRing R s)^3)
  have h9 : IsUnit (9:NodeRing R s) := by convert hthree.pow 2 using 1 <;> norm_num
  exact h9.mul ((g⁻¹).isUnit.pow 3)
end ArithCoh.Parshin.PicardToricIntegration
