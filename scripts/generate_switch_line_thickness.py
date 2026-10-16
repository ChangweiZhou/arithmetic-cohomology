#!/usr/bin/env python3
"""Generate kernel-checkable finite certificates for the explicit binary model."""
from pathlib import Path
import json,itertools
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/switch_line_thickness_20261016'
DEST=ROOT/'RequestProject/Parshin/SwitchLineThickness'
d=json.loads((SRC/'MODEL.json').read_text());N=len(d['normalizers'])
head='noncomputable section\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
ns='ArithCoh.Parshin.SwitchLineThickness.Model'
def vec(xs,f=str):
 vals=[f(x) for x in xs]
 def rec(lo,hi):
  if hi-lo==1:return vals[lo]
  m=(lo+hi)//2
  return f'(if i.val<{m} then {rec(lo,m)} else {rec(m,hi)})'
 return '(fun i => '+rec(0,len(vals))+')'

def ls(xs,f=str):return '['+','.join(f(x) for x in xs)+']'
def bo(x):return 'true' if x else 'false'
def wr(name,s):
 p=DEST/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def pre(imports):return ''.join('import RequestProject.Parshin.SwitchLineThickness.'+x+'\n' for x in imports)+head+'namespace '+ns+'\n'
rot=d['rotations'];norm=d['normalizers'];lags=d['lagrangians']
txt='import Mathlib.Tactic\nimport Mathlib.LinearAlgebra.Matrix.ToLin\n'+head+'namespace '+ns+'\n'
txt+='''abbrev Point := Fin 64
abbrev Kernel := Fin 135
abbrev Rotation := Fin 32
abbrev Normalizer := Fin 49
abbrev Case := Fin 24
abbrev Config := Fin 4 → Rotation
abbrev V := Fin 6 → ZMod 2

def decode (x : Point) : V := fun i => if x.val.testBit i.val then 1 else 0
def pair (x y : Point) : ZMod 2 :=
  decode x 0*decode y 4+decode x 4*decode y 0+
  decode x 1*decode y 5+decode x 5*decode y 1+
  decode x 2*decode y 3+decode x 3*decode y 2
'''
txt+='def rotationColumns : Rotation → Fin 6 → Point := '+vec(rot,lambda r:vec(r['matrix']))+'\n'
txt+='def rotationPoints : Rotation → Point → Point := '+vec(rot,lambda r:vec(r['points']))+'\n'
txt+='def rotationKernels : Rotation → Kernel → Kernel := '+vec(rot,lambda r:vec(r['lagrangians']))+'\n'
txt+='def rotationInverse : Rotation → Rotation := '+vec([j^1 for j in range(32)])+'\n'
txt+='def lagList : Kernel → List Point := '+vec(lags,ls)+'\n'
txt+='def lagPoints : Kernel → Fin 8 → Point := '+vec(lags,vec)+'\n'
txt+='def basis : Kernel → Fin 3 → Point := '+vec(d['lagrangian_bases'],vec)+'\n'
txt+='def candidate (j : Kernel) : Finset Point := (lagList j).toFinset\n'
txt+='def planeList : Rotation → List Point := '+vec(rot,lambda r:ls(r['plane']))+'\n'
Jpairs=[(0,4),(1,5),(2,3)]
def pair(x,y):return sum(((x>>i&1)*(y>>j&1)+(x>>j&1)*(y>>i&1)) for i,j in Jpairs)%2
perps=[[x for x in range(64) if all(not pair(x,y) for y in r['plane'])] for r in rot]
txt+='def perpList : Rotation → List Point := '+vec(perps,ls)+'\n'
txt+='def split : Rotation → Kernel → Bool := '+vec(rot,lambda r:vec(r['split'],bo))+'\n'
txt+='def representatives : Case → Config := '+vec(d['cases'],lambda r:vec(r['generators']))+'\n'
txt+='def fingerprint : Kernel → ℕ := '+vec([sum(1<<x for x in L) for L in lags])+'\n'
def fp_tree(es):
 if not es:return '(0:Kernel)'
 m,j=es[len(es)//2]
 return f'(if x={m} then {j} else if x<{m} then {fp_tree(es[:len(es)//2])} else {fp_tree(es[len(es)//2+1:])})'
txt+='def fingerprintInverse (x : ℕ) : Kernel := '+fp_tree(sorted((sum(1<<a for a in L),j) for j,L in enumerate(lags)))+'\n'
txt+='''def encode (v : V) : Point := ⟨(∑ i : Fin 6, if v i=0 then 0 else 2^i.val) % 64,Nat.mod_lt _ (by norm_num)⟩
theorem encode_decode : ∀ x, encode (decode x)=x := by decide +kernel
theorem all_decodings_distinct : ∀ x y : Point, decode x=decode y → x=y := by
  intro x y h
  have hh := congrArg encode h
  simpa only [encode_decode] using hh
theorem lag_lists_size : ∀ j, (candidate j).card=8 := by decide +kernel
theorem fingerprint_value : ∀ j, (∑ x ∈ candidate j,2^x.val)=fingerprint j := by decide +kernel
theorem fingerprint_restore : ∀ j, fingerprintInverse (fingerprint j)=j := by decide +kernel
theorem fingerprint_injective : ∀ j k, fingerprint j=fingerprint k → j=k := by
  intro j k h
  have hh := congrArg fingerprintInverse h
  simpa only [fingerprint_restore] using hh
theorem lag_candidates_distinct : ∀ j k, candidate j=candidate k → j=k := by
  intro j k h
  apply fingerprint_injective
  rw [← fingerprint_value j,← fingerprint_value k,h]
theorem lag_list_eq : ∀ j, lagList j=(List.finRange 8).map (lagPoints j) := by decide +kernel
theorem lag_isotropic_entries : ∀ j, ∀ x y : Fin 8, pair (lagPoints j x) (lagPoints j y)=0 := by decide +kernel
theorem lag_isotropic : ∀ j, ∀ x ∈ candidate j, ∀ y ∈ candidate j, pair x y=0 := by
  intro j x hx y hy
  simp only [candidate,List.mem_toFinset,lag_list_eq,List.mem_map] at hx hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact lag_isotropic_entries j a b
theorem split_is_direct : ∀ g j, split g j=decide
+    (((candidate j) ∩ (planeList g).toFinset).card*
+      ((candidate j) ∩ (perpList g).toFinset).card=8) := by decide +kernel
'''.replace('\n+','\n')
txt+='end '+ns+'\n';wr('ModelData.lean',txt)
image_codes=[[sum(lags[r['lagrangians'][j]].index(r['points'][x]) << (3*a) for a,x in enumerate(L)) for j,L in enumerate(lags)] for r in rot]
txt=pre(['ModelData'])+'def imageCode : Rotation → Kernel → ℕ := '+vec(image_codes,vec)+'\n'+'''theorem rotationInverse_inverse : ∀ g, rotationInverse (rotationInverse g)=g := by decide +kernel
theorem rotation_point_inverse : ∀ g x, rotationPoints (rotationInverse g) (rotationPoints g x)=x := by decide +kernel
theorem rotation_kernel_inverse : ∀ g x, rotationKernels (rotationInverse g) (rotationKernels g x)=x := by decide +kernel

def pointRotation (g : Rotation) : Equiv.Perm Point :=
  ⟨rotationPoints g,rotationPoints (rotationInverse g),rotation_point_inverse g,
   by intro x; simpa only [rotationInverse_inverse] using rotation_point_inverse (rotationInverse g) x⟩
def kernelRotation (g : Rotation) : Equiv.Perm Kernel :=
  ⟨rotationKernels g,rotationKernels (rotationInverse g),rotation_kernel_inverse g,
   by intro x; simpa only [rotationInverse_inverse] using rotation_kernel_inverse (rotationInverse g) x⟩
def matrix (g : Rotation) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i j => decode (rotationColumns g j) i

theorem actual_linear_entries : ∀ g x i, decode (rotationPoints g x) i=
    decode (rotationColumns g 0) i*decode x 0+
    (decode (rotationColumns g 1) i*decode x 1+
    (decode (rotationColumns g 2) i*decode x 2+
    (decode (rotationColumns g 3) i*decode x 3+
    (decode (rotationColumns g 4) i*decode x 4+
     decode (rotationColumns g 5) i*decode x 5)))) := by decide +kernel
theorem actual_linear_action (g : Rotation) (x : Point) : decode (rotationPoints g x)=Matrix.mulVec (matrix g) (decode x) := by
  funext i
  rw [actual_linear_entries]
  simp [Matrix.mulVec,dotProduct,matrix,Fin.sum_univ_succ]
theorem order_three : ∀ g, (pointRotation g)^3=1 ∧ pointRotation g ≠ 1 := by decide +kernel
theorem isotropic_plane_fixed : ∀ g, pointRotation g 1=1 ∧ pointRotation g 2=2 := by decide +kernel
def imageEntry (g : Rotation) (j : Kernel) (a : Fin 8) : Fin 8 :=
  ⟨((imageCode g j) / 2^(3*a.val)) % 8,Nat.mod_lt _ (by norm_num)⟩
theorem actual_entry_images : ∀ g j a, rotationPoints g (lagPoints j a)=lagPoints (rotationKernels g j) (imageEntry g j a) := by decide +kernel

theorem candidate_member (j : Kernel) (x : Point) : x ∈ candidate j ↔ ∃ a : Fin 8, lagPoints j a=x := by
  simp [candidate,lag_list_eq]

theorem point_kernel_action (g : Rotation) (j : Kernel) : (candidate j).image (rotationPoints g)=candidate (rotationKernels g j) := by
  have hsub : (candidate j).image (rotationPoints g) ⊆ candidate (rotationKernels g j) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,rfl⟩ := (candidate_member j x).mp hx
    exact (candidate_member _ _).mpr ⟨imageEntry g j a,(actual_entry_images g j a).symm⟩
  apply Finset.eq_of_subset_of_card_le hsub
  have hinj : Function.Injective (rotationPoints g) := (pointRotation g).injective
  rw [Finset.card_image_of_injective _ hinj,lag_lists_size,lag_lists_size]
'''
txt+='def infinityColumns : Fin 6 → Point := '+vec(d['infinity'])+'\n'
inf=[x^((2 if x&16 else 0))^((1 if x&32 else 0)) for x in range(64)]
txt+='def infinityPoints : Point → Point := '+vec(inf)+'\n'
txt+='''def infinity : Equiv.Perm Point :=
  ⟨infinityPoints,infinityPoints,by decide +kernel,by decide +kernel⟩
theorem infinity_nontrivial : infinity ≠ 1 ∧ infinity^2=1 := by decide +kernel
theorem infinity_central : ∀ g, infinity*pointRotation g=pointRotation g*infinity := by decide +kernel

def product (c : Config) : Equiv.Perm Point :=
  pointRotation (c 0)*pointRotation (c 1)*pointRotation (c 2)*pointRotation (c 3)
def basisPoint : Fin 6 → Point := ![1,2,4,8,16,32]
def basisRelation (c : Config) : Prop := ∀ i : Fin 6, product c (basisPoint i)=infinity (basisPoint i)
instance basisRelationDecidable (c : Config) : Decidable (basisRelation c) := inferInstanceAs (Decidable (∀ i : Fin 6, _))
'''
txt+='end '+ns+'\n';wr('ModelAction.lean',txt)
txt=pre(['ModelAction'])
for nm,key,ty,fn in [('normalPoints','points','Normalizer → Point → Point',vec),('normalInversePoints','inverse_points','Normalizer → Point → Point',vec),('normalKernels','lagrangians','Normalizer → Kernel → Kernel',vec),('normalInverseKernels','inverse_lagrangians','Normalizer → Kernel → Kernel',vec),('conjugate','conjugates','Normalizer → Rotation → Rotation',vec)]:txt+=f'def {nm} : {ty} := '+vec(norm,lambda x:fn(x[key]))+'\n'
txt+='def first : Rotation → Normalizer := '+vec(d['first_normalizer'])+'\n'
txt+='def selector : Rotation → Rotation → Case × Normalizer := '+vec(d['normalized_selector'],lambda a:vec(a,lambda x:'('+','.join(map(str,x))+')'))+'\n'
txt+='''theorem normal_point_left : ∀ n x, normalInversePoints n (normalPoints n x)=x := by decide +kernel
theorem normal_point_right : ∀ n x, normalPoints n (normalInversePoints n x)=x := by decide +kernel
theorem normal_kernel_left : ∀ n x, normalInverseKernels n (normalKernels n x)=x := by decide +kernel
theorem normal_kernel_right : ∀ n x, normalKernels n (normalInverseKernels n x)=x := by decide +kernel

def pointNormalizer (n : Normalizer) : Equiv.Perm Point :=
  ⟨normalPoints n,normalInversePoints n,normal_point_left n,normal_point_right n⟩
def kernelNormalizer (n : Normalizer) : Equiv.Perm Kernel :=
  ⟨normalKernels n,normalInverseKernels n,normal_kernel_left n,normal_kernel_right n⟩
theorem first_normalizes : ∀ g, conjugate (first g) g=0 := by decide +kernel
'''
txt+='end '+ns+'\n';wr('NormalizerData.lean',txt)
for block in range(7):
 txt=pre(['NormalizerData'])
 for n in range(block*7,block*7+7):
  txt+=f'''theorem point_intertwine_{n} : ∀ g x, normalPoints {n} (rotationPoints g x)=rotationPoints (conjugate {n} g) (normalPoints {n} x) := by decide +kernel
theorem kernel_intertwine_{n} : ∀ g x, normalKernels {n} (rotationKernels g x)=rotationKernels (conjugate {n} g) (normalKernels {n} x) := by decide +kernel
theorem point_conjugacy_{n} : ∀ g, pointNormalizer {n}*pointRotation g*(pointNormalizer {n})⁻¹=pointRotation (conjugate {n} g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints {n} (rotationPoints g (normalInversePoints {n} x))=rotationPoints (conjugate {n} g) x
  simpa only [normal_point_right] using point_intertwine_{n} g (normalInversePoints {n} x)
theorem kernel_conjugacy_{n} : ∀ g, kernelNormalizer {n}*kernelRotation g*(kernelNormalizer {n})⁻¹=kernelRotation (conjugate {n} g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels {n} (rotationKernels g (normalInverseKernels {n} x))=rotationKernels (conjugate {n} g) x
  simpa only [normal_kernel_right] using kernel_intertwine_{n} g (normalInverseKernels {n} x)
theorem split_conjugacy_{n} : ∀ g j, split g j=split (conjugate {n} g) (normalKernels {n} j) := by decide +kernel
theorem infinity_intertwine_{n} : ∀ x, normalPoints {n} (infinityPoints x)=infinityPoints (normalPoints {n} x) := by decide +kernel
theorem infinity_conjugacy_{n} : pointNormalizer {n}*infinity*(pointNormalizer {n})⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints {n} (infinityPoints (normalInversePoints {n} x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_{n} (normalInversePoints {n} x)
'''
 txt+='end '+ns+'\n';wr(f'Normalizer/Part{block}.lean',txt)
txt=pre([f'Normalizer.Part{i}' for i in range(7)])
for name,typ in [('point_conjugacy','∀ g, pointNormalizer n*pointRotation g*(pointNormalizer n)⁻¹=pointRotation (conjugate n g)'),('kernel_conjugacy','∀ g, kernelNormalizer n*kernelRotation g*(kernelNormalizer n)⁻¹=kernelRotation (conjugate n g)'),('split_conjugacy','∀ g j, split g j=split (conjugate n g) (kernelNormalizer n j)'),('infinity_conjugacy','pointNormalizer n*infinity*(pointNormalizer n)⁻¹=infinity')]:
 txt+=f'theorem {name} (n : Normalizer) : {typ} := by\n  fin_cases n\n'
 for n in range(N):txt+=f'  · exact {name}_{n}\n'
txt+='end '+ns+'\n';wr('Normalizer.lean',txt)
# Classification is checked on six actual vector images and explicit witnesses,
# rather than trusting Python group-order labels or a search result.
for b in range(8):
 txt=pre(['NormalizerData'])
 for a in range(4*b,4*b+4):
  txt+=f'''theorem select_{a} : ∀ b c : Rotation, basisRelation ![{a},b,c,0] → True := by intros; trivial
'''.replace(f'! [{a}',f'![{a}') if False else ''
  txt+=f'''theorem select_{a} : ∀ b c : Rotation, basisRelation ![0,{a},b,c] →
    ∀ i : Fin 4, representatives (selector {a} b).1 i=
      conjugate (selector {a} b).2 ((![0,{a},b,c]:Config) i) := by decide +kernel
'''
 txt+='end '+ns+'\n';wr(f'Classification/Part{b}.lean',txt)
# All orbit partitions carry path witnesses from their roots, so invariant
# super-sets cannot masquerade as actual generated orbits.
txt=pre(['ModelAction'])
txt+='def labels : Case → Kernel → Fin 8 := '+vec(d['cases'],lambda r:vec(r['label']))+'\n'
txt+='def roots : Case → Fin 8 → Kernel := '+vec(d['cases'],lambda r:vec(r['roots']))+'\n'
txt+='def paths : Case → Kernel → List (Fin 4) := '+vec(d['cases'],lambda r:vec(r['words'],ls))+'\n'
txt+='''def run (c : Config) : List (Fin 4) → Kernel → Kernel
  | [],x => x
  | i::is,x => run c is (kernelRotation (c i) x)
def cell (c : Case) (r : Fin 8) : Finset Kernel := Finset.univ.filter (fun x => labels c x=r)
'''
txt+='def counts : Case → Fin 8 → ℕ := '+vec(d['cases'],lambda r:vec(r['counts']))+'\n'
txt+='def splitCounts : Case → Fin 8 → Fin 4 → ℕ := '+vec(d['cases'],lambda r:vec(r['splits'],vec))+'\n'
txt+='end '+ns+'\n';wr('OrbitData.lean',txt)
for b in range(6):
 txt=pre(['OrbitData'])
 for c in range(4*b,4*b+4):
  txt+=f'''theorem partition_{c} : ∀ i x, labels {c} (kernelRotation (representatives {c} i) x)=labels {c} x := by decide +kernel
theorem paths_{c} : ∀ x, run (representatives {c}) (paths {c} x) (roots {c} (labels {c} x))=x := by decide +kernel
theorem counts_{c} : ∀ r, (cell {c} r).card=counts {c} r := by decide +kernel
theorem split_counts_{c} : ∀ r i, ((cell {c} r).filter (fun x => split (representatives {c} i) x)).card=splitCounts {c} r i := by decide +kernel
theorem quarter_{c} : ∀ r i, counts {c} r ≤ 4*splitCounts {c} r i := by decide +kernel
'''
 txt+='end '+ns+'\n';wr(f'Orbits/Part{b}.lean',txt)
# Completeness: every independent isotropic encoded basis is in the list.
# Binary search supplies a witness, not a trusted membership assertion.
def mask(L):return sum(1<<x for x in L)
entries=sorted((mask(L),j) for j,L in enumerate(lags))
def tree(es):
 if not es:return '(0:Kernel)'
 k,j=es[len(es)//2];return f'(if m={k} then {j} else if m<{k} then {tree(es[:len(es)//2])} else {tree(es[len(es)//2+1:])})'
txt=pre(['ModelData'])+'''def xor (a b : Point) : Point := ⟨Nat.xor a.val b.val % 64,Nat.mod_lt _ (by norm_num)⟩
def spanPoints (a b c : Point) : List Point := [0,a,b,c,xor a b,xor a c,xor b c,xor (xor a b) c]
def spanMask (a b c : Point) : ℕ := ((spanPoints a b c).map (fun x => 2^x.val)).foldl Nat.lor 0
def independent (a b c : Point) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ c ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ xor a b
instance independentDecidable (a b c : Point) : Decidable (independent a b c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
'''
txt+='def choose (m : ℕ) : Kernel := '+tree(entries)+'\n'
txt+='def lagMask (j : Kernel) : ℕ := ((lagList j).map (fun x => 2^x.val)).foldl Nat.lor 0\n'
txt+='end '+ns+'\n';wr('CompletenessData.lean',txt)
for b in range(8):
 txt=pre(['CompletenessData'])
 for a in range(8*b,8*b+8):
  txt+=f'''theorem complete_{a} : ∀ b c : Point, independent {a} b c → pair {a} b=0 → pair {a} c=0 → pair b c=0 →
    spanMask {a} b c=lagMask (choose (spanMask {a} b c)) := by decide +kernel
'''
 txt+='end '+ns+'\n';wr(f'Completeness/Part{b}.lean',txt)
txt=pre(['OrbitData'])
txt+='def wrong : Config := '+vec(d['wrong_generators'])+'\n'
txt+='''def blind : Finset Kernel := Finset.univ.filter (fun x => ∀ i : Fin 4, split (wrong i) x=false)
theorem wrong_product : product wrong=1 := by decide +kernel
theorem wrong_blind_count : blind.card=54 := by decide +kernel
theorem wrong_blind_stable : ∀ i x, x ∈ blind → kernelRotation (wrong i) x ∈ blind := by decide +kernel
end '''+ns+'\n';wr('WrongRelation.lean',txt)
print(json.dumps({'generated_normalizers':N,'classes':24,'kernels':135,'classification_blocks':8,'basis_completeness_blocks':8}))
