#!/usr/bin/env python3
"""Deterministically translate archived exact data to kernel-checked finite statements.
The algebraic-geometric and analytic bridges are kept explicit in Geometry.lean.
"""
from pathlib import Path
import json
from collections import deque
ROOT=Path(__file__).resolve().parents[1];SRC=ROOT/'docs/Parshin/sources/depth_two_kzero_20261017';D=ROOT/'RequestProject/Parshin/DepthTwoKZero'
c=json.loads((SRC/'kzero_certificate.json').read_text());o=json.loads((SRC/'compatibility_orbits.json').read_text());t=json.loads((SRC/'corrected/theta_certificate.json').read_text());p=json.loads((SRC/'period_certificate.json').read_text())
NS='ArithCoh.Parshin.DepthTwoKZero'
def vec(xs,f=str):
 a=list(map(f,xs))
 def rec(l,r):
  if r-l==1:return a[l]
  m=(l+r)//2;return f'(if i.val<{m} then {rec(l,m)} else {rec(m,r)})'
 return '(fun i => '+rec(0,len(a))+')'
def pre(*imports):return ''.join('import '+i+'\n' for i in imports)+'noncomputable section\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nnamespace '+NS+'\nopen DepthTwoPacket.Model\n'
def write(n,s):
 q=D/(n+'.lean');q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s+'end '+NS+'\n')
def integer(x):return '('+str(x)+')'if x<0 else str(x)
def rat(x):return '('+x+')'if '/'in x or x.startswith('-')else x
def matrix(a):return vec(a,lambda r:vec(r,lambda x:rat(str(x))))
s=pre('RequestProject.Parshin.DepthTwoPacket.Packet')
s+='''abbrev Line := Fin 63
abbrev Gen := Fin 10

def intPair (x y : Fin 6 → ℤ) : ℤ :=
 x 0*y 1-x 1*y 0+x 2*y 3-x 3*y 2+x 4*y 5-x 5*y 4
def gaussianI (v : Fin 6 → ℤ) : Fin 6 → ℤ := ![-v 1,v 0,-v 3,v 2,-v 5,v 4]
def norm (v : Fin 6 → ℤ) : ℤ := ∑ k, (v k)^2
def primitiveParity (v : Fin 6 → ℤ) : Prop :=
 ¬ (v 0%2=v 1%2 ∧ v 2%2=v 3%2 ∧ v 4%2=v 5%2)
instance (v : Fin 6 → ℤ) : Decidable (primitiveParity v) := inferInstanceAs (Decidable (¬ _))
'''
s+='def lineVector : Line → Fin 6 → ℤ := '+vec(c['lines'],lambda r:vec(r['primitive_gaussian_vector'],integer))+'\n'
s+='def basis : Line → Fin 2 → Fin 6 → ℤ := '+vec(c['lines'],lambda r:vec(list(zip(*r['normal_lattice_basis'])),lambda q:vec(q,integer)))+'\n'
for n,k in [('sourceDegree','source_polarization_degree'),('enlargement','enlargement_index'),('normValue','norm')]:s+=f'def {n} : Line → ℕ := '+vec(c['lines'],lambda r:str(r[k]))+'\n'
s+='''def calculatedPoint (l : Line) (z : Fin 16) : V := fun k =>
 ((z.val%4:ℕ):ZMod 4)*(basis l 0 k:ZMod 4)+((z.val/4:ℕ):ZMod 4)*(basis l 1 k:ZMod 4)
'''
s+='def point : Line → Fin 16 → V := '+vec(c['lines'],lambda r:vec([[((z%4)*r['normal_lattice_basis'][k][0]+(z//4)*r['normal_lattice_basis'][k][1])%4 for k in range(6)]for z in range(16)],vec))+'\n'
s+='''def torsion (l : Line) : Finset V := Finset.univ.image (point l)
def meetCount (p : Index) (l : Line) : ℕ :=
 (Finset.univ.filter (fun z : Fin 16 => member p (point l z))).card
def principal (p : Index) (l : Line) : Prop := meetCount p l=4*sourceDegree l
instance (p : Index) (l : Line) : Decidable (principal p l) := inferInstanceAs (Decidable (_=_))
def principalLines (p : Index) : Finset Line := Finset.univ.filter (principal p)
def factorCount (p : Index) : ℕ := (principalLines p).card

def framedMember (B : Fin 3 → V) (pi : Fin 3 → Fin 6) (v : V) : Bool :=
 let c := code (v (pi 0)) (v (pi 1)) (v (pi 2))
 decide ((fun k => coord c 0*B 0 k+coord c 1*B 1 k+coord c 2*B 2 k)=v)
def directMember (B : Fin 3 → V) (pi : Fin 3 → Fin 6) (v : V) : Bool :=
 decide ((fun k => v (pi 0)*B 0 k+v (pi 1)*B 1 k+v (pi 2)*B 2 k)=v)
theorem framed_member_eq (B : Fin 3 → V) (pi : Fin 3 → Fin 6) (v : V) :
 framedMember B pi v=directMember B pi v := by
 have hh := decode_code (v (pi 0)) (v (pi 1)) (v (pi 2))
 simp only [framedMember,hh.1,hh.2.1,hh.2.2,directMember]
theorem member_direct (p : Index) (v : V) : member p v=directMember (rows p) (pivot p) v :=
 framed_member_eq (rows p) (pivot p) v
def framedLines (B : Fin 3 → V) (pi : Fin 3 → Fin 6) : Finset Line :=
 (Finset.univ.filter (fun l : Line =>
 (Finset.univ.filter (fun z : Fin 16 => framedMember B pi (point l z))).card=4*sourceDegree l))
def directLines (B : Fin 3 → V) (pi : Fin 3 → Fin 6) : Finset Line :=
 (Finset.univ.filter (fun l : Line =>
 (Finset.univ.filter (fun z : Fin 16 => directMember B pi (point l z))).card=4*sourceDegree l))
theorem framed_lines_eq (B : Fin 3 → V) (pi : Fin 3 → Fin 6) : framedLines B pi=directLines B pi := by
 simp only [framedLines,directLines,framed_member_eq]
'''
directions=[[l for l,line in enumerate(c['lines'])if j in line['principal_packet_positions']]for j in range(576)]
s+='def recordedLines : Index → Finset Line := '+vec(directions,lambda ls:'{'+','.join(map(str,ls))+'}' if ls else '∅')+'\n'
s+='def directionList : Index → List Line := '+vec(directions,lambda ls:'['+','.join(map(str,ls))+']')+'\n'
s+='def recordedCount : Index → ℕ := '+vec(c['factor_counts'])+'\n'
s+='def glueVector : Fin 8 → Fin 6 → ZMod 2 := '+vec(c['binary_glue'],vec)+'\n'
s+='''def glue : Finset (Fin 6 → ZMod 2) := Finset.univ.image glueVector
def binaryI (v : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 := ![-v 1,v 0,-v 3,v 2,-v 5,v 4]
def parityVector (v : Fin 6 → ℤ) : Fin 6 → ZMod 2 := fun k => v k
'''
write('Data',s)
# Specialize the actual three-row frames before large kernel reductions.
pd=json.loads((ROOT/'docs/Parshin/sources/depth_two_packet_20261016/CERTIFICATE_DATA.json').read_text())
frame_rows=[pd['bases'][j]for j in pd['packet']];frame_piv=[pd['pivots'][j]for j in pd['packet']]
for b in range(36):
 s=pre('RequestProject.Parshin.DepthTwoKZero.Data')
 s+=f'theorem lines_{b} : ∀ i, principalLines (blockIndex {b} i)=recordedLines (blockIndex {b} i) := by\n intro i; fin_cases i\n'
 for k in range(16):
  j=b*16+k
  B=vec(frame_rows[j],vec);P=vec(frame_piv[j])
  s+=f' · change framedLines {B} {P}='+(('{'+','.join(map(str,directions[j]))+'}') if directions[j] else '∅')+'\n   rw [framed_lines_eq]\n   decide +kernel\n'
 write(f'Counts/Part{b}',s)
s=pre('Mathlib.Data.Finset.Pairwise',*[f'RequestProject.Parshin.DepthTwoKZero.Counts.Part{b}'for b in range(36)])
s+='theorem lines_verified (p : Index) : principalLines p=recordedLines p := by\n  rw [← reassemble p]\n  generalize hb : block p=b\n  fin_cases b\n'
for b in range(36):s+=f'  · exact lines_{b} (offset p)\n'
s+='''theorem recorded_line_counts : ∀ p, (recordedLines p).card=recordedCount p := by decide +kernel
theorem factors_verified (p : Index) : factorCount p=recordedCount p := by
 unfold factorCount; rw [lines_verified]; exact recorded_line_counts p
theorem directions_eq : ∀ p, (directionList p).toFinset=recordedLines p := by decide +kernel
theorem triple_orthogonality : ∀ p, (directionList p).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by decide +kernel
theorem recorded_orthogonal : ∀ p, (recordedLines p : Set Line).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by decide +kernel
theorem actual_orthogonal (p : Index) : (principalLines p : Set Line).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by
 rw [lines_verified]; exact recorded_orthogonal p
theorem recorded_partition :
 (Finset.univ.filter (fun p => recordedCount p=0)).card=464 ∧
 (Finset.univ.filter (fun p => recordedCount p=1)).card=72 ∧
 (Finset.univ.filter (fun p => recordedCount p=3)).card=40 := by decide +kernel
theorem recorded_exhaustive : ∀ p, recordedCount p=0 ∨ recordedCount p=1 ∨ recordedCount p=3 := by decide +kernel
theorem actual_partition :
 (Finset.univ.filter (fun p => factorCount p=0)).card=464 ∧
 (Finset.univ.filter (fun p => factorCount p=1)).card=72 ∧
 (Finset.univ.filter (fun p => factorCount p=3)).card=40 := by simpa only [factors_verified] using recorded_partition
theorem explicit_no_principal : factorCount 0=0 := factors_verified 0
theorem explicit_bad_basis : rows (17:Index)=![![0,1,0,0,0,0],![0,0,1,0,0,2],![0,0,0,2,1,2]] := by decide +kernel
theorem explicit_bad_has_three : factorCount 17=3 := factors_verified 17
'''
write('Counts',s)
# Actual orbit paths by BFS.
perms=o['permutations'];invs=[[pm.index(i)for i in range(576)]for pm in perms];labels=[0]*576;paths=[None]*576;roots=[]
for lab,orb in enumerate(o['orbits']):
 root=orb[0];roots.append(root);paths[root]=[];todo=deque([root])
 while todo:
  a=todo.popleft();labels[a]=lab
  for g,pm in enumerate(perms):
   b=pm[a]
   if paths[b] is None:paths[b]=paths[a]+[g];todo.append(b)
 assert set(orb)=={j for j in range(576)if paths[j] is not None and labels[j]==lab}
s=pre('RequestProject.Parshin.DepthTwoKZero.Data','RequestProject.Parshin.SwitchLineThickness.OrbitCertificate')
s+='def actionMatrix : Gen → Fin 6 → Fin 6 → ZMod 4 := '+vec(o['matrices'],lambda m:vec(m,lambda r:vec([a%4 for a in r])))+'\n'
s+='''def transform (g : Gen) (v : V) : V := fun k => ∑ j, actionMatrix g k j*v j
'''
def sparse(m):
 terms=[]
 for row in m:
  ts=[f'({a%4}:ZMod 4)*v {j}' for j,a in enumerate(row)if a%4]
  terms.append('+'.join(ts)if ts else '0')
 return '(fun v => !['+','.join(terms)+'])'
s+='def directTransform : Gen → V → V := '+vec(o['matrices'],sparse)+'\n'
s+="""theorem transform_direct (g : Gen) (v : V) : transform g v=directTransform g v := by
 fin_cases g <;> funext k <;> fin_cases k <;>
 simp [transform,directTransform,actionMatrix,Fin.sum_univ_succ] <;> ring
"""
for name,val in [('perm',perms),('inverse',invs)]:s+='def '+name+' : Gen → Index → Index := '+vec(val,vec)+'\n'
s+='def label : Index → Fin 3 := '+vec(labels)+'\n'
s+='def root : Fin 3 → Index := '+vec(roots)+'\n'
s+='def path : Index → List Gen := '+vec(paths,lambda w:'['+','.join(map(str,w))+']')+'\n'
s+='''theorem inverse_left : ∀ g p, inverse g (perm g p)=p := by decide +kernel
theorem inverse_right : ∀ g p, perm g (inverse g p)=p := by decide +kernel
def action (g : Gen) : Equiv.Perm Index := ⟨perm g,inverse g,inverse_left g,inverse_right g⟩
theorem label_preserved : ∀ g p, label (perm g p)=label p := by decide +kernel
theorem words_reach : ∀ p, SwitchLineThickness.Orbit.run action (path p) (root (label p))=p := by decide +kernel
theorem roots_label : ∀ r, label (root r)=r := by decide +kernel
theorem cell_sizes : ∀ r : Fin 3, (Finset.univ.filter (fun p => label p=r)).card=192 := by decide +kernel
'''
s+='def badWitness : Fin 3 → Index := '+vec([next(j for j in orb if c['factor_counts'][j]>0)for orb in o['orbits']])+'\n'
s+='''theorem bad_witness : ∀ r, label (badWitness r)=r ∧ recordedCount (badWitness r)>0 := by decide +kernel
theorem cell_colors : ∀ r : Fin 3,
 (Finset.univ.filter (fun p => label p=r ∧ recordedCount p=0)).card=(if r=0 then 144 else 160) ∧
 (Finset.univ.filter (fun p => label p=r ∧ recordedCount p=1)).card=(if r=0 then 8 else 32) ∧
 (Finset.univ.filter (fun p => label p=r ∧ recordedCount p=3)).card=(if r=0 then 40 else 0) := by decide +kernel
'''
escape=[]
for j in range(576):
 bad=next(k for k in o['orbits'][labels[j]] if c['factor_counts'][k]>0)
 word=sum(([g]*3 for g in reversed(paths[j])),[])+paths[bad]
 x=j
 for g in word:x=perms[g][x]
 assert x==bad
 escape.append(word)
s+='def escape : Index → List Gen := '+vec(escape,lambda w:'['+','.join(map(str,w))+']')+'\n'
s+="theorem escape_reaches : ∀ p, SwitchLineThickness.Orbit.run action (escape p) p=badWitness (label p) := by decide +kernel\n"
write('OrbitData',s)
# Small blocks keep direct kernel reduction bounded without thousands of
# duplicated tactic-generated goals and literal frames.
for b in range(36):
 s=pre('RequestProject.Parshin.DepthTwoKZero.OrbitData')
 s+=f'theorem transport_{b} : ∀ i g r, member (perm g (blockIndex {b} i)) (transform g (rows (blockIndex {b} i) r))=true := by\n simp only [transform_direct,member_direct]\n decide +kernel\n'
 write(f'TransportChecks/Part{b}',s)
s=pre(*[f'RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part{b}'for b in range(36)])
s+='''theorem generator_images (g : Gen) (p : Index) (r : Fin 3) : member (perm g p) (transform g (rows p r))=true := by
 rw [← reassemble p]
 generalize hb : block p=b
 fin_cases b
'''
for b in range(36):s+=f' · exact transport_{b} (offset p) g r\n'
write('Transport',s)
# Theta endpoints from corrected INT ONLY certificate.
s=pre('Mathlib.Tactic','RequestProject.Parshin.DepthTwoKZero.Data')
s+='abbrev Characteristic := Fin 36\n'
for name,key in [('thetaA','a'),('thetaB','b')]:s+=f'def {name} : Characteristic → Fin 3 → Fin 2 := '+vec(t['rows'],lambda r:vec(r[key]))+'\n'
for name,key in [('reLo','real_interval'),('imLo','imag_interval')]:
 for end in [0,1]:s+=f'def {name if end==0 else name.replace("Lo","Hi")} : Characteristic → ℤ := '+vec(t['rows'],lambda r:integer(int(r[key][end])))+'\n'
s+='def scale : ℤ := 2^128\n'
s+='''def selectedLower (j : Characteristic) : ℤ := max (max (reLo j) (-reHi j)) (max (imLo j) (-imHi j))
theorem interval_order : ∀ j, reLo j ≤ reHi j ∧ imLo j ≤ imHi j := by decide +kernel
theorem interval_gap : ∀ j, 11*scale < 20*selectedLower j := by decide +kernel
theorem all_characteristics_even : ∀ j,
 (∑ k, ((thetaA j k).val*(thetaB j k).val))%2=0 := by decide +kernel
def evenCode (j : Characteristic) : ℕ :=
 (thetaA j 0).val+2*(thetaA j 1).val+4*(thetaA j 2).val+
 8*(thetaB j 0).val+16*(thetaB j 1).val+32*(thetaB j 2).val
theorem characteristics_distinct : Function.Injective evenCode := by decide +kernel
theorem complete_even_characteristics : ∀ a b : Fin 3 → Fin 2,
 (∑ k, ((a k).val*(b k).val))%2=0 → ∃ j, thetaA j=a ∧ thetaB j=b := by decide +kernel
theorem theta_margin : (1/2:ℚ)<11/20-1/1000 := by norm_num
theorem rational_tail_budget : (216:ℚ)/230400/(1-1/16)=1/1000 := by norm_num
theorem exp_partial_small : (16:ℚ)<∑ j ∈ Finset.range 4, (27/8:ℚ)^j/(j.factorial:ℚ) := by norm_num [Finset.sum_range_succ]
theorem exp_partial_large : (230400:ℚ)<∑ j ∈ Finset.range 31, (867/64:ℚ)^j/(j.factorial:ℚ) := by norm_num [Finset.sum_range_succ]
'''
write('ThetaData',s)
# Rational lattice equalities, not a claim of algebraic polarized-Jacobian identification.
s=pre('Mathlib.Tactic','RequestProject.Parshin.DepthTwoKZero.Data')
s+='def J : Matrix (Fin 6) (Fin 6) ℚ := '+matrix([[1 if k==j+1 and j%2==0 else -1 if j==k+1 and k%2==0 else 0 for k in range(6)]for j in range(6)])+'\n'
for name,key in [('sourceBasis','source_lattice_basis'),('T','normal_basis'),('targetBasis','target_lattice_basis'),('targetSymplectic','target_symplectic_basis')]:s+=f'def {name} : Matrix (Fin 6) (Fin 6) ℚ := '+matrix(p[key])+'\n'
for name,key in [('X','real_times_8'),('Y','imag_times_8')]:s+=f'def {name} : Matrix (Fin 3) (Fin 3) ℚ := '+matrix(p[key])+'\n'
s+='''theorem source_symplectic : T.transpose * (2 • J) * T=J := by decide +kernel
theorem target_symplectic : targetSymplectic.transpose * (8 • J) * targetSymplectic=J := by decide +kernel
theorem marked_basis : T.mulVec ![1,0,0,0,0,0]=![1,0,0,0,0,0] ∧
 T.mulVec ![3,2,1,0,0,0]=![0,1,0,0,0,0] := by decide +kernel
theorem period_symmetric : X.transpose=X ∧ Y.transpose=Y := by decide +kernel
def lowerMatrix : Matrix (Fin 3) (Fin 3) ℚ := 2 • Y-1
theorem lower_minors : lowerMatrix 0 0=3 ∧
 lowerMatrix 0 0*lowerMatrix 1 1-lowerMatrix 0 1*lowerMatrix 1 0=5 ∧
 lowerMatrix.det=3 := by decide +kernel

theorem binary_fermat_identity {R : Type*} [CommRing R] (x z : R) :
 3*((x^2+2*z^2)*(x^2-8*x*z-2*z^2))=4*(x-z)^4-(x+2*z)^4 := by ring
'''
write('Lattice',s)
print('Generated kzero membership blocks, actual orbit words and corrected integer theta endpoints')
# Additional finite completeness and arithmetic certificates.
s=pre('RequestProject.Parshin.DepthTwoKZero.Data')
s+='''theorem point_formula : ∀ l z, point l z=calculatedPoint l z := by decide +kernel
theorem glue_size : glue.card=8 := by decide +kernel
theorem glue_intersection : ∀ v : Fin 6 → ZMod 2,
 (v∈glue ∧ binaryI v∈glue) ↔
 (v 0=v 1 ∧ v 2=v 3 ∧ v 4=v 5 ∧ v 0+v 2+v 4=0) := by decide +kernel

theorem primitive_not_index_four (r : Fin 6 → ℤ) (hr : primitiveParity r) :
 ¬ (parityVector r∈glue ∧ binaryI (parityVector r)∈glue) := by
 intro h
 obtain ⟨h0,h1,h2,_⟩ := (glue_intersection _).mp h
 apply hr
 exact ⟨(ZMod.intCast_eq_intCast_iff' _ _ 2).mp h0,
 (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h1,
 (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h2⟩

theorem line_arithmetic : ∀ l, norm (lineVector l)=normValue l ∧
 primitiveParity (lineVector l) ∧ 2*normValue l=enlargement l*sourceDegree l ∧
 enlargement l≤2 ∧ (sourceDegree l=2 ∨ sourceDegree l=4) := by decide +kernel

theorem degree_distribution :
 (Finset.univ.filter (fun l => sourceDegree l=2)).card=15 ∧
 (Finset.univ.filter (fun l => sourceDegree l=4)).card=48 := by decide +kernel

theorem norm_distribution :
 (Finset.univ.filter (fun l => normValue l=1)).card=3 ∧
 (Finset.univ.filter (fun l => normValue l=2)).card=12 ∧
 (Finset.univ.filter (fun l => normValue l=4)).card=48 := by decide +kernel

theorem point_injective : ∀ l, Function.Injective (point l) := by decide +kernel
theorem torsion_card (l : Line) : (torsion l).card=16 := by
 rw [torsion,Finset.card_image_of_injective _ (point_injective l)]; rfl

theorem meet_count_card (p : Index) (l : Line) :
 (spanSet p ∩ torsion l).card=meetCount p l := by
 have hi := DepthTwoPacket.Model.intersection_image_card (spanSet p) (point l) Finset.univ (point_injective l)
 simpa only [torsion,meetCount,membership] using hi

theorem degree_pairing : ∀ l, intPair (basis l 0) (basis l 1)=sourceDegree l ∨
 intPair (basis l 0) (basis l 1)=-(sourceDegree l:ℤ) := by decide +kernel

def minor (l : Line) (j k : Fin 6) : ℤ := basis l 0 j*basis l 1 k-basis l 0 k*basis l 1 j
'''
# Coefficients Bezout minors for gcd=1; finite existence of ±1 minor may fail, use all gcd.
s+='''def minorGcd (l : Line) : ℕ := (Finset.univ : Finset (Fin 6 × Fin 6)).gcd
 (fun jk => (minor l jk.1 jk.2).natAbs)
theorem line_saturation_minors : ∀ l, minorGcd l=1 := by decide +kernel

/-- Pullback degree four and at most sixteen torsion points force this bound.
The geometric identification of n,h,d,m is an explicit caller input. -/
theorem norm_bound (n h d m : ℕ) (hn : 2*n=h*d) (hh : h≤2)
 (hm : m≤16) (hp : 4*d=m) : n≤4 := by nlinarith

def enlargementOf (r : Fin 6 → ℤ) : ℕ :=
 (Finset.univ.filter (fun t : Fin 4 => parityVector
  (((t.val%2:ℕ):ℤ) • r+((t.val/2:ℕ):ℤ) • gaussianI r)∈glue)).card
def candidateDegree (r : Fin 6 → ℤ) : Prop :=
 2*norm r=enlargementOf r ∨ 2*norm r=2*enlargementOf r ∨ 2*norm r=4*enlargementOf r
instance (r : Fin 6 → ℤ) : Decidable (candidateDegree r) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def boundedVector (c : Fin 15625) : Fin 6 → ℤ := fun k => ((c.val/5^k.val%5:ℕ):ℤ)-2

def rotate (u : Fin 4) (r : Fin 6 → ℤ) : Fin 6 → ℤ :=
 if u=0 then r else if u=1 then gaussianI r else if u=2 then -r else -gaussianI r
'''
# Inverse table for all 4 unit multiples, sparse binary search by base5 code.
lookup=[]
for j,line in enumerate(c['lines']):
 r=line['primitive_gaussian_vector'];ir=sum(([-r[k+1],r[k]]for k in range(0,6,2)),[])
 for u,v in enumerate([r,ir,[-a for a in r],[-a for a in ir]]):
  code=sum((v[k]+2)*5**k for k in range(6));lookup.append((code,j,u))
assert len(set(x[0]for x in lookup))==252
lookup.sort()
def inv(es):
 if not es:return '(0,0)'
 mid=len(es)//2;code,j,u=es[mid]
 return f'(if c.val={code} then ({j},{u}) else if c.val<{code} then {inv(es[:mid])} else {inv(es[mid+1:])})'
s+='def locate (c : Fin 15625) : Line × Fin 4 := '+inv(lookup)+'\n'
s+='''def boundedCode (a b : Fin 125) : Fin 15625 := ⟨a.val*125+b.val,by omega⟩
'''
write('FiniteFacts',s)
for part in range(5):
 s=pre('RequestProject.Parshin.DepthTwoKZero.FiniteFacts')
 s+=f'''theorem bounded_part_{part} : ∀ a : Fin 25, ∀ b : Fin 125,
 let c := boundedCode ⟨{part}*25+a.val,by omega⟩ b
 0<norm (boundedVector c) → norm (boundedVector c)≤4 → primitiveParity (boundedVector c) → candidateDegree (boundedVector c) →
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by decide +kernel
'''
 write(f'BoundedChecks/Part{part}',s)
s=pre(*[f'RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part{part}'for part in range(5)])
s+='''theorem bounded_complete_digits (a b : Fin 125) :
 let c := boundedCode a b
 0<norm (boundedVector c) → norm (boundedVector c)≤4 → primitiveParity (boundedVector c) → candidateDegree (boundedVector c) →
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by
 have hcases : a.val/25=0 ∨ a.val/25=1 ∨ a.val/25=2 ∨ a.val/25=3 ∨ a.val/25=4 := by omega
 rcases hcases with hq|hq|hq|hq|hq
'''
for part in range(5):
 s+=f''' · have he : (⟨{part}*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_{part} ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
'''
s+='''theorem bounded_complete (c : Fin 15625) (h0 : 0<norm (boundedVector c))
 (h4 : norm (boundedVector c)≤4) (hp : primitiveParity (boundedVector c)) (hd : candidateDegree (boundedVector c)) :
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by
 have he : boundedCode ⟨c.val/125,by omega⟩ ⟨c.val%125,Nat.mod_lt _ (by norm_num)⟩=c := by
  apply Fin.ext; simp [boundedCode]; omega
 exact he ▸ bounded_complete_digits ⟨c.val/125,by omega⟩ ⟨c.val%125,Nat.mod_lt _ (by norm_num)⟩ (he.symm ▸ h0) (he.symm ▸ h4) (he.symm ▸ hp) (he.symm ▸ hd)
'''
write('Completeness',s)

extra=json.loads((SRC/'LATTICE_DATA.json').read_text())
s=pre('RequestProject.Parshin.DepthTwoKZero.Lattice')
for n,a in extra.items():s+=f'def {n} : Matrix (Fin {len(a)}) (Fin {len(a[0])}) ℚ := '+matrix(a)+'\n'
s+='''theorem source_basis_change : sourceBasis*MtoT=T ∧ T*TtoM=sourceBasis ∧
 MtoT*TtoM=1 ∧ TtoM*MtoT=1 := by decide +kernel
theorem target_basis_change : targetBasis*GtoTp=targetSymplectic ∧ targetSymplectic*TptoG=targetBasis ∧
 GtoTp*TptoG=1 ∧ TptoG*GtoTp=1 := by decide +kernel
theorem target_contains_source_and_kernel : targetBasis*GtoT=T ∧ targetBasis*GtoKernel=(1/4:ℚ) • (T*Kstar) := by decide +kernel
theorem source_kernel_contains_target : T*targetZ+(1/4:ℚ) • (T*Kstar*targetC)=targetBasis := by decide +kernel
'''
for n in ['MtoT','TtoM','GtoTp','TptoG','GtoT','GtoKernel','targetZ','targetC']:
 s+=f'theorem {n}_integral : ∀ i j, ({n} i j).den=1 := by decide +kernel\n'
s+='''theorem A_inverse : Ar*inverseAr-Ai*inverseAi=1 ∧ Ar*inverseAi+Ai*inverseAr=0 := by decide +kernel
theorem normalized_period : Ar*X-Ai*Y=(8:ℚ) • Br ∧ Ar*Y+Ai*X=(8:ℚ) • Bi := by decide +kernel

theorem positive_lower_form (x y z : ℝ) (h : x≠0 ∨ y≠0 ∨ z≠0) :
 0<3*x^2+4*x*y+8*x*z+3*y^2+8*y*z+7*z^2 := by
 have hid : 3*x^2+4*x*y+8*x*z+3*y^2+8*y*z+7*z^2=
 3*(x+2/3*y+4/3*z)^2+5/3*(y+4/5*z)^2+3/5*z^2 := by ring
 have h1 := sq_nonneg (x+2/3*y+4/3*z)
 have h2 := sq_nonneg (y+4/5*z)
 have h3 := sq_nonneg z
 by_contra hn
 have hz2 : z^2=0 := by nlinarith
 have hz := sq_eq_zero_iff.mp hz2
 have hy2 : (y+4/5*z)^2=0 := by nlinarith
 have hy := sq_eq_zero_iff.mp hy2
 rw [hz] at hy
 norm_num at hy
 have hx2 : (x+2/3*y+4/3*z)^2=0 := by nlinarith
 have hx := sq_eq_zero_iff.mp hx2
 rw [hy,hz] at hx
 norm_num at hx
 exact h.elim (fun hh => hh hx) (fun hh => hh.elim (fun hh => hh hy) (fun hh => hh hz))
'''
write('Period',s)
# Link every saturated integer torsion basis back to its Gaussian line.
linecoords=json.loads((SRC/'LINE_COORDINATES.json').read_text())
s=pre('RequestProject.Parshin.DepthTwoKZero.Period')
s+='def lineCoordinates : Line → Matrix (Fin 2) (Fin 2) ℚ := '+vec(linecoords,matrix)+'\n'
s+='''theorem gaussian_line_basis : ∀ l i k,
 T.mulVec (fun j => (basis l i j:ℚ)) k=
 lineCoordinates l 0 i*(lineVector l k:ℚ)+lineCoordinates l 1 i*(gaussianI (lineVector l) k:ℚ) := by decide +kernel
theorem gaussian_index : ∀ l,
 (enlargement l:ℚ)*(lineCoordinates l).det=1 ∨
 (enlargement l:ℚ)*(lineCoordinates l).det= -1 := by decide +kernel
theorem period_kernel_agrees : ∀ i j, Kstar i j=((rows 0 j i).val:ℚ) := by decide +kernel
'''
write('LineLattice',s)
