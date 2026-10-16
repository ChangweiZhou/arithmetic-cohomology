import RequestProject.Parshin.SwitchLineThickness.Normalizer
import RequestProject.Parshin.SwitchLineThickness.Classification.Part0
import RequestProject.Parshin.SwitchLineThickness.Classification.Part1
import RequestProject.Parshin.SwitchLineThickness.Classification.Part2
import RequestProject.Parshin.SwitchLineThickness.Classification.Part3
import RequestProject.Parshin.SwitchLineThickness.Classification.Part4
import RequestProject.Parshin.SwitchLineThickness.Classification.Part5
import RequestProject.Parshin.SwitchLineThickness.Classification.Part6
import RequestProject.Parshin.SwitchLineThickness.Classification.Part7
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model

theorem selected (a b c : Rotation) (h : basisRelation ![0,a,b,c]) :
    ∀ i : Fin 4, representatives (selector a b).1 i=
      conjugate (selector a b).2 ((![0,a,b,c]:Config) i) := by
  fin_cases a
  · exact select_0 b c h
  · exact select_1 b c h
  · exact select_2 b c h
  · exact select_3 b c h
  · exact select_4 b c h
  · exact select_5 b c h
  · exact select_6 b c h
  · exact select_7 b c h
  · exact select_8 b c h
  · exact select_9 b c h
  · exact select_10 b c h
  · exact select_11 b c h
  · exact select_12 b c h
  · exact select_13 b c h
  · exact select_14 b c h
  · exact select_15 b c h
  · exact select_16 b c h
  · exact select_17 b c h
  · exact select_18 b c h
  · exact select_19 b c h
  · exact select_20 b c h
  · exact select_21 b c h
  · exact select_22 b c h
  · exact select_23 b c h
  · exact select_24 b c h
  · exact select_25 b c h
  · exact select_26 b c h
  · exact select_27 b c h
  · exact select_28 b c h
  · exact select_29 b c h
  · exact select_30 b c h
  · exact select_31 b c h

def normalized (c : Config) : Config := fun i => conjugate (first (c 0)) (c i)
def chosenCase (c : Config) : Case := (selector (normalized c 1) (normalized c 2)).1
def second (c : Config) : Normalizer := (selector (normalized c 1) (normalized c 2)).2

theorem normalized_product (c : Config) :
    product (normalized c)=pointNormalizer (first (c 0))*product c*(pointNormalizer (first (c 0)))⁻¹ := by
  unfold product normalized
  rw [← point_conjugacy,← point_conjugacy,← point_conjugacy,← point_conjugacy]
  group

theorem normalization_correct (c : Config) (h : product c=infinity) :
    ∀ i, representatives (chosenCase c) i=
      conjugate (second c) (conjugate (first (c 0)) (c i)) := by
  have hp : product (normalized c)=infinity := by
    rw [normalized_product,h,infinity_conjugacy]
  have h0 : normalized c 0=0 := first_normalizes (c 0)
  have hc : (![0,normalized c 1,normalized c 2,normalized c 3]:Config)=normalized c := by
    funext i
    fin_cases i <;> simp [h0]
  have hr : basisRelation ![0,normalized c 1,normalized c 2,normalized c 3] := by
    rw [hc]
    intro i
    exact Equiv.congr_fun hp (basisPoint i)
  have hh := selected _ _ _ hr
  rw [hc] at hh
  intro i
  exact hh i

def transport (c : Config) : Equiv.Perm Kernel := kernelNormalizer (second c)*kernelNormalizer (first (c 0))

theorem transport_action (c : Config) (h : product c=infinity) (i : Fin 4) (x : Kernel) :
    transport c (kernelRotation (c i) x)=
      kernelRotation (representatives (chosenCase c) i) (transport c x) := by
  have hc1 := Equiv.congr_fun (kernel_conjugacy (first (c 0)) (c i)) (kernelNormalizer (first (c 0)) x)
  have hc2 := Equiv.congr_fun (kernel_conjugacy (second c) (conjugate (first (c 0)) (c i)))
    (kernelNormalizer (second c) (kernelNormalizer (first (c 0)) x))
  simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self] at hc1 hc2
  unfold transport
  simp only [Equiv.Perm.mul_apply]
  rw [hc1,hc2,← normalization_correct c h i]

theorem transport_split (c : Config) (h : product c=infinity) (i : Fin 4) (x : Kernel) :
    split (c i) x=split (representatives (chosenCase c) i) (transport c x) := by
  rw [split_conjugacy (first (c 0)) (c i) x,
    split_conjugacy (second c) (conjugate (first (c 0)) (c i)),← normalization_correct c h i]
  rfl
end ArithCoh.Parshin.SwitchLineThickness.Model
