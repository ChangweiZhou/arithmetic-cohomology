module
public import RequestProject.Parshin.PrymOneNodeRealization.SelectedProducts
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymOneNodeRealization

/-- Actual block coordinates: root first, then its three symmetric monomials. -/
def rootColumn (root : Fin 63) (monomial : Fin 3) : Fin 189 :=
  finProdFinEquiv (root,monomial)

def geometricColumnWeight (toric : Fin 63 → Bool) (j : Fin 189) : ℕ :=
  let p := (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).symm j
  if toric p.1 then ![2,1,0] p.2 else 0

/-- Wirtinger regular squares, good ramified opposite squares, ordinary
residue square. The ordinary Hodge basis is (beta,alpha), toric first. -/
def geometricColumnSelection (W R O : Fin 63) : Fin 6 → Fin 189 :=
  ![rootColumn W 0,rootColumn W 1,rootColumn W 2,
    rootColumn R 0,rootColumn R 2,rootColumn O 0]

theorem geometricColumnSelection_injective (toric : Fin 63 → Bool)
    (W R O : Fin 63) (hWR : W ≠ R) (hW : toric W = false)
    (hR : toric R = false) (hO : toric O = true) :
    Function.Injective (geometricColumnSelection W R O) := by
  have hWO : W ≠ O := by intro h; simpa [hW,hO] using congrArg toric h
  have hRO : R ≠ O := by intro h; simpa [hR,hO] using congrArg toric h
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [geometricColumnSelection,rootColumn,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

theorem geometricColumnSelection_weights (toric : Fin 63 → Bool)
    (W R O : Fin 63) (hW : toric W = false)
    (hR : toric R = false) (hO : toric O = true) :
    (fun i => geometricColumnWeight toric (geometricColumnSelection W R O i)) =
      ![0,0,0,0,0,2] := by
  ext i
  fin_cases i <;> simp [geometricColumnWeight,geometricColumnSelection,rootColumn,hW,hR,hO]

/-- Named cover/base-change column identifications connect the constructed
sections to the full stable source. The selected matrix equality is deduced;
it is not a prescribed rank or limiting-minor hypothesis. -/
theorem full_source_selected_products {k E V OSpace F : Type*}
    [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (mu : E →ₗ[k] F) (coords : F ≃ₗ[k] (Fin 6 → k))
    (columns : Fin 189 → E) (W R O : Fin 63)
    (regular : Fin 3 → E) (ramColumn : V → E) (ordinaryColumn : OSpace → E)
    (a b : V) (beta : OSpace)
    (hregular : ∀ i, columns (rootColumn W i) = regular i)
    (ha : columns (rootColumn R 0) = ramColumn a)
    (hb : columns (rootColumn R 2) = ramColumn b)
    (hbeta : columns (rootColumn O 0) = ordinaryColumn beta) :
    (Matrix.of fun i j => coords (mu (columns j)) i).submatrix id
      (geometricColumnSelection W R O) =
      Matrix.of fun i j => coords (mu
        (![regular 0,regular 1,regular 2,ramColumn a,ramColumn b,ordinaryColumn beta] j)) i := by
  ext i j
  fin_cases j <;> simp [geometricColumnSelection,hregular,ha,hb,hbeta]

end ArithCoh.Parshin.PrymOneNodeRealization
