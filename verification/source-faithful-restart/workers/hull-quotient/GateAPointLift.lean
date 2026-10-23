import ActualConstructedArithmeticProjection
import ActualThetaNativeEvaluationBinding
import LocalSourceBindingGraphPoints

/-!
# Gate A, obligation 3 (first comparison map): tempered point lifts at the SAME marked points

The original `PiX h27 D w` is the automorphism group of the generic fibre functor on the ORIGINAL
tempered cover category `TempObj` of the characteristic-zero Galois presentation of the original
local curve (`temperedPi1` of lana-agents/tempered-fundamental-groups, identified there with
André's group by its Theorem A). Its objects are levels (finite étale `R`-algebras `B`) with
projective `O`-models `𝒯` and covering spaces of the special fibre `|𝒯_s|`; `Π_X` acts on their
fibres. So the source category is NOT a category of formal root covers, and no algebraization of
formal schemes is needed to make `Π_X` act on its own covers.

Existing checked inputs used here (unchanged):
* `originalPointAction`: the full `G_K` action on the rational tempered fibre at the ORIGINAL
  constructed residue `originalPointResidue h27 D w htwo hw z j` (specialization is Galois invariant);
* `originalPointPath_nonempty`: a tempered endpoint path (natural isomorphism of fibre functors on
  the WHOLE original `TempObj`) from that rational fibre to the generic fibre of `PiX`;
* `temperedTransport_comparison`, `transported_action_arithmetic`, the arithmetic surjectivity of
  `restriction ∘ tempToEtale`, and the constructed `ArithmeticProjection` `projection`.

New results:
* `transport_shiftPath`: changing the endpoint path by `g ∈ Π_X` conjugates the transport by `g`;
* `exists_marked_endpointPath`: a tempered endpoint path whose transported point action is an
  EXACT arithmetic section (the constant defect of an arbitrary path is removed by an element of
  `Π_X` with prescribed arithmetic image — no conjugation of `G_K` itself is used);
* `pointSection_comparison`: the transported point action maps under the ORIGINAL `tempToEtale` to
  `etaleDecomposition` of the SAME residue `S` and the induced étale path `γ`;
* `pointSection_mem_graphKernel`: a continuous point section lands in the kernel of EVERY
  `GraphCharacter` (compact image in the discrete `ℤ`);
* `nativeCoverPointLift_of_le`, `nativeCoverPointLift_top`: an inhabitant of the consumer premise
  type `NativeCoverPointLift` for the constructed `projection`, ANY graph character `C`, the
  original residue `S = originalPointResidue … j` and the induced path `γ`, for every subgroup
  `H ≤ Π_Y` containing the point image (in particular `H = ⊤`).

SCOPE: this supplies the point-lift premises `P0`, `P i` of `JointNativeAt` relative to `H`
containing the decomposition image. It does NOT construct the canonical graph character on the
original `Π_X`, identify the doubled subgroup `H`, construct `E`, or prove `hJoint`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Pi1.Orbifold

namespace Iut.SourceFaithful.GateAPointLift

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
open ActualOriginalThetaResiduePaths ActualOriginalThetaResidueConstruction
open ActualOriginalThetaConstantRestriction ActualOriginalThetaConstructedMarkedPath
open LocalTemperedNativePoint LocalTemperedPointSection LocalTemperedPathSection
open ActualThetaNativeEvaluationBinding

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- The original native Galois group is compact (Krull topology of the retained `G_K`). -/
local instance nativeCompact : CompactSpace (GK h27 D w) :=
  inferInstanceAs (CompactSpace
    (Iut.Frobenioid.PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w)))

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- Changing a tempered endpoint path by an element of the ORIGINAL generic `Π_X`. -/
def shiftPath (eta : EndpointPath h27 D w htwo hw z j) (g : PiX h27 D w) :
    EndpointPath h27 D w htwo hw z j :=
  eta ≪≫ (show genericTemperedFibre h27 D w ≅ genericTemperedFibre h27 D w from g)

/-- **Changing the path by `g` conjugates the transport by `g`.** -/
theorem transport_shiftPath (eta : EndpointPath h27 D w htwo hw z j) (g : PiX h27 D w)
    (a : FibreAut (originalPointFibre h27 D w htwo hw z j)) :
    temperedTransport h27 D w htwo hw z j (shiftPath h27 D w htwo hw z j eta g) a =
      g * temperedTransport h27 D w htwo hw z j eta a * g⁻¹ := by
  have h := transport_conjugacy eta (shiftPath h27 D w htwo hw z j eta g) a
  have hg : (show FibreAut (genericTemperedFibre h27 D w) from
      eta.symm ≪≫ shiftPath h27 D w htwo hw z j eta g) = g :=
    Iso.symm_self_id_assoc _ _
  rw [hg] at h
  exact h

/-- **A marked tempered endpoint path**: its transported point action is an exact section of the
original arithmetic projection `restriction ∘ tempToEtale`. -/
theorem exists_marked_endpointPath :
    ∃ eta : EndpointPath h27 D w htwo hw z j, ∀ sigma : GK h27 D w,
      restriction h27 D w (tempToEtale h27 D w (temperedTransport h27 D w htwo hw z j eta
        (originalPointAction h27 D w htwo hw z j sigma))) = sigma := by
  obtain ⟨eta⟩ := originalPointPath_nonempty h27 D w htwo hw z j
  obtain ⟨gamma₀, -, hgamma₀⟩ := exists_constructed_marked_path h27 D w htwo hw z j
  obtain ⟨-, -, -, hsurj⟩ := exists_original_arithmetic_section h27 D w htwo hw z j
  obtain ⟨g, hg⟩ := hsurj (constantDefect h27 D w htwo hw z j eta gamma₀)⁻¹
  have hg' : restriction h27 D w (tempToEtale h27 D w g) =
      (constantDefect h27 D w htwo hw z j eta gamma₀)⁻¹ := hg
  refine ⟨shiftPath h27 D w htwo hw z j eta g, fun sigma => ?_⟩
  rw [transport_shiftPath]
  simp only [map_mul, map_inv]
  rw [transported_action_arithmetic h27 D w htwo hw z j eta gamma₀ hgamma₀, hg']
  group

/-- The chosen marked tempered endpoint path at the original residue of label `j`. -/
def markedPath : EndpointPath h27 D w htwo hw z j :=
  Classical.choose (exists_marked_endpointPath h27 D w htwo hw z j)

theorem markedPath_spec (sigma : GK h27 D w) :
    restriction h27 D w (tempToEtale h27 D w (temperedTransport h27 D w htwo hw z j
      (markedPath h27 D w htwo hw z j) (originalPointAction h27 D w htwo hw z j sigma))) = sigma :=
  Classical.choose_spec (exists_marked_endpointPath h27 D w htwo hw z j) sigma

/-- The induced étale geometric path at the SAME original residue. -/
def markedGamma : GeometricPath h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j) :=
  inducedEtalePath h27 D w htwo hw z j (markedPath h27 D w htwo hw z j)

/-- The tempered point section: the original point action transported along a tempered path. -/
def pointSection (eta : EndpointPath h27 D w htwo hw z j) : GK h27 D w →* PiX h27 D w :=
  (temperedTransport h27 D w htwo hw z j eta).comp (originalPointAction h27 D w htwo hw z j)

theorem pointSection_continuous (eta : EndpointPath h27 D w htwo hw z j) :
    Continuous (pointSection h27 D w htwo hw z j eta) :=
  (temperedTransport_continuous h27 D w htwo hw z j eta).comp
    (originalPointAction_continuous h27 D w htwo hw z j)

/-- **The tempered point section lies over the étale decomposition of the SAME residue.** -/
theorem pointSection_comparison (eta : EndpointPath h27 D w htwo hw z j) :
    (tempToEtale h27 D w).comp (pointSection h27 D w htwo hw z j eta) =
      etaleDecomposition h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
        (inducedEtalePath h27 D w htwo hw z j eta) := by
  apply MonoidHom.ext
  intro sigma
  rw [MonoidHom.comp_apply, pointSection, MonoidHom.comp_apply, temperedTransport_comparison,
    LocalTemperedPointComparison.originalPointComparison_action]
  rfl

/-- The marked point section is an exact arithmetic section at the étale level. -/
theorem markedGamma_section :
    (restriction h27 D w).comp (etaleDecomposition h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) (markedGamma h27 D w htwo hw z j)) =
      MonoidHom.id _ := by
  rw [markedGamma, ← pointSection_comparison]
  apply MonoidHom.ext
  intro sigma
  exact markedPath_spec h27 D w htwo hw z j sigma

/-- **A continuous section from the compact `G_K` lands in the kernel of every graph character**
(its image in the discrete torsion-free `ℤ` is a finite subgroup, hence trivial; this is the
existing `compact_to_graph_trivial`). -/
theorem compact_character_trivial (C : GraphCharacter h27 D w) (s : GK h27 D w →* PiX h27 D w)
    (hs : Continuous s) (sigma : GK h27 D w) : C.character (s sigma) = 1 :=
  LocalSourceBindingGraphPoints.compact_to_graph_trivial (C.character.comp s)
    (C.continuous_character.comp hs) sigma

theorem pointSection_mem_graphKernel (C : GraphCharacter h27 D w)
    (eta : EndpointPath h27 D w htwo hw z j) (sigma : GK h27 D w) :
    pointSection h27 D w htwo hw z j eta sigma ∈ C.character.ker :=
  (MonoidHom.mem_ker).mpr
    (compact_character_trivial h27 D w C _ (pointSection_continuous h27 D w htwo hw z j eta) sigma)

/-- The marked point section, valued in the ORIGINAL graph kernel `Π_Y`. -/
def graphSection (C : GraphCharacter h27 D w) : GK h27 D w →* PiY h27 D w C :=
  (pointSection h27 D w htwo hw z j (markedPath h27 D w htwo hw z j)).codRestrict _
    (pointSection_mem_graphKernel h27 D w htwo hw z j C _)

theorem graphSection_continuous (C : GraphCharacter h27 D w) :
    Continuous (graphSection h27 D w htwo hw z j C) :=
  (pointSection_continuous h27 D w htwo hw z j _).subtype_mk _

/-- **The consumer premise `NativeCoverPointLift`** at the ORIGINAL residue of label `j` with the
induced path, for the constructed projection, ANY graph character, and every `H ≤ Π_Y`
containing the point image. -/
def nativeCoverPointLift_of_le (C : GraphCharacter h27 D w) (H : Subgroup (PiY h27 D w C))
    (hH : ∀ sigma, graphSection h27 D w htwo hw z j C sigma ∈ H) :
    NativeCoverPointLift h27 D w (ActualConstructedArithmeticProjection.projection h27 D w htwo hw)
      C H htwo hw z j (originalPointResidue h27 D w htwo hw z j)
      (markedGamma h27 D w htwo hw z j) :=
  ⟨(graphSection h27 D w htwo hw z j C).codRestrict H hH,
    (graphSection_continuous h27 D w htwo hw z j C).subtype_mk _,
    by
      rw [markedGamma, ← pointSection_comparison]
      rfl,
    markedGamma_section h27 D w htwo hw z j⟩

/-- The point lift for `H = Π_Y` (no condition). -/
def nativeCoverPointLift_top (C : GraphCharacter h27 D w) :
    NativeCoverPointLift h27 D w (ActualConstructedArithmeticProjection.projection h27 D w htwo hw)
      C ⊤ htwo hw z j (originalPointResidue h27 D w htwo hw z j)
      (markedGamma h27 D w htwo hw z j) :=
  nativeCoverPointLift_of_le h27 D w htwo hw z j C ⊤ fun _ => Subgroup.mem_top _

end Iut.SourceFaithful.GateAPointLift

#print axioms Iut.SourceFaithful.GateAPointLift.exists_marked_endpointPath
#print axioms Iut.SourceFaithful.GateAPointLift.pointSection_comparison
#print axioms Iut.SourceFaithful.GateAPointLift.compact_character_trivial
#print axioms Iut.SourceFaithful.GateAPointLift.nativeCoverPointLift_of_le
#print axioms Iut.SourceFaithful.GateAPointLift.nativeCoverPointLift_top
