#!/usr/bin/env python3
"""Generate proof data; Lean verifies every finite certificate used below."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1];SRC=ROOT/'docs/Parshin/sources/depth_two_packet_20261016';D=ROOT/'RequestProject/Parshin/DepthTwoPacket'
d=json.loads((SRC/'CERTIFICATE_DATA.json').read_text());ids=d['packet'];rows=[d['bases'][i]for i in ids];pivs=[d['pivots'][i]for i in ids]
NS='ArithCoh.Parshin.DepthTwoPacket.Model'
def vec(xs,f=str):
 a=list(map(f,xs))
 def rec(l,r):
  if r-l==1:return a[l]
  m=(l+r)//2;return f'(if i.val<{m} then {rec(l,m)} else {rec(m,r)})'
 return '(fun i => '+rec(0,len(a))+')'
def pre(*imports):return ''.join('import '+i+'\n' for i in imports)+'noncomputable section\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nnamespace '+NS+'\n'
def write(n,s):
 p=D/(n+'.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s+'end '+NS+'\n')
def rawvec(B,c):return [sum(c[j]*B[j][k]for j in range(3))%4 for k in range(6)]
def enc(v):return sum(v[k]*4**k for k in range(6))
def h(x):return ((x*1103515245+12345)^((x*2654435761+1013904223)//128))%2147483647
stamps=[sum(h(enc(rawvec(B,[(c//4**j)%4 for j in range(3)])))for c in range(64))for B in rows]
assert len(set(stamps))==576
s=pre('Mathlib.Tactic')
s+='''abbrev V := Fin 6 → ZMod 4
abbrev Index := Fin 576
abbrev Coeff := Fin 64
abbrev Plane := Fin 256

def coord (c : Coeff) (i : Fin 3) : ZMod 4 := (c.val / 4^i.val : ℕ)
def code (a b c : ZMod 4) : Coeff := Fin.ofNat 64 (a.val+4*b.val+16*c.val)
def pair (x y : V) : ZMod 4 :=
  x 0*y 1-x 1*y 0+x 2*y 3-x 3*y 2+x 4*y 5-x 5*y 4
'''
s+='def rows : Index → Fin 3 → V := '+vec(rows,lambda B:vec(B,vec))+'\n'
s+='def pivot : Index → Fin 3 → Fin 6 := '+vec(pivs,vec)+'\n'
s+='''def span (p : Index) (c : Coeff) : V := fun k =>
  coord c 0*rows p 0 k+coord c 1*rows p 1 k+coord c 2*rows p 2 k
def recover (p : Index) (v : V) : Coeff := code (v (pivot p 0)) (v (pivot p 1)) (v (pivot p 2))
def member (p : Index) (v : V) : Bool := decide (span p (recover p v)=v)
def spanSet (p : Index) : Finset V := Finset.univ.image (span p)
def u (a : Fin 16) : V := ![(a.val%4:ℕ),2*(a.val/4:ℕ),(a.val/4:ℕ),0,0,0]
def Uset : Finset V := Finset.univ.image u
def parameter (p : Plane) (i : Fin 4) : ZMod 4 := (p.val/4^i.val:ℕ)
def tail (p : Plane) (z : Fin 16) : V :=
  let x : ZMod 4 := (z.val%4:ℕ)
  let y : ZMod 4 := (z.val/4:ℕ)
  let a := parameter p 0*x+parameter p 2*y
  let b := parameter p 1*x+parameter p 3*y
  ![a,0,b,2*a,x,y]
def tailSet (p : Plane) : Finset V := Finset.univ.image (tail p)
def inW (v : V) : Prop := v 1=0 ∧ v 3=2*v 0
instance (v : V) : Decidable (inW v) := inferInstanceAs (Decidable (_ ∧ _))
def evenTail (v : V) : Prop := (v 4).val%2=0 ∧ (v 5).val%2=0
instance (v : V) : Decidable (evenTail v) := inferInstanceAs (Decidable (_ ∧ _))
def evenIndex (z : Fin 16) : Prop := z.val%4%2=0 ∧ z.val/4%2=0
instance (z : Fin 16) : Decidable (evenIndex z) := inferInstanceAs (Decidable (_ ∧ _))
def evenCode (i : Fin 4) : Fin 16 := Fin.ofNat 16 (2*(i.val%2)+8*(i.val/2))
def binaryPlane (p : Fin 16) : Plane := Fin.ofNat 256
  (p.val%2+4*(p.val/2%2)+16*(p.val/4%2)+64*(p.val/8))
def reducePlane (p : Plane) : Fin 16 := Fin.ofNat 16
  (p.val%4%2+2*(p.val/4%4%2)+4*(p.val/16%4%2)+8*(p.val/64%4%2))
def smallCount (p : Index) (b : Fin 16) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => member p (tail (binaryPlane b) (evenCode i)))).card
def uCount (p : Index) : ℕ := (Finset.univ.filter (fun a : Fin 16 => member p (u a))).card

def pointCode (v : V) : ℕ := v 0 |>.val +4*(v 1).val+16*(v 2).val+64*(v 3).val+256*(v 4).val+1024*(v 5).val
def pointHash (v : V) : ℕ := Nat.xor (pointCode v*1103515245+12345)
  ((pointCode v*2654435761+1013904223)/128) % 2147483647
def signature (p : Index) : ℕ := ∑ c : Coeff, pointHash (span p c)
'''.replace('v 0 |>.val','(v 0).val')
s+='def stamp : Index → ℕ := '+vec(stamps)+'\n'
def inv(es):
 if not es:return '(0:Index)'
 m,j=es[len(es)//2];return f'(if x={m} then {j} else if x<{m} then {inv(es[:len(es)//2])} else {inv(es[len(es)//2+1:])})'
s+='def unstamp (x : ℕ) : Index := '+inv(sorted((x,j)for j,x in enumerate(stamps)))+'\n'
s+='''def blockIndex (b : Fin 36) (i : Fin 16) : Index := ⟨b.val*16+i.val,by omega⟩
def block (p : Index) : Fin 36 := ⟨p.val/16,by omega⟩
def offset (p : Index) : Fin 16 := ⟨p.val%16,Nat.mod_lt _ (by norm_num)⟩
theorem reassemble (p : Index) : blockIndex (block p) (offset p)=p := by apply Fin.ext; simp [blockIndex,block,offset]; omega
'''
write('Data',s)
for b in range(36):
 s=pre('RequestProject.Parshin.DepthTwoPacket.Data')
 s+=f'''theorem u_count_{b} : ∀ i, uCount (blockIndex {b} i)=2 := by decide +kernel
theorem short_{b} : ∀ i c, inW (span (blockIndex {b} i) c) → evenTail (span (blockIndex {b} i) c) := by decide +kernel
theorem small_{b} : ∀ i b, smallCount (blockIndex {b} i) b ≤ 2 := by decide +kernel
theorem signature_{b} : ∀ i, signature (blockIndex {b} i)=stamp (blockIndex {b} i) := by decide +kernel
'''
 write(f'Certificates/Part{b}',s)
s=pre('RequestProject.Parshin.DepthTwoPacket.Data')
s+='''theorem pivot_identity : ∀ p r s, rows p r (pivot p s)=if r=s then 1 else 0 := by decide +kernel
theorem row_isotropy : ∀ p r s, pair (rows p r) (rows p s)=0 := by decide +kernel
theorem restore_stamp : ∀ p, unstamp (stamp p)=p := by decide +kernel
theorem decode_code : ∀ a b c : ZMod 4, coord (code a b c) 0=a ∧ coord (code a b c) 1=b ∧ coord (code a b c) 2=c := by decide +kernel
theorem encode_coord : ∀ c, code (coord c 0) (coord c 1) (coord c 2)=c := by decide +kernel
theorem u_injective : Function.Injective u := by decide +kernel
theorem two_digits_injective : ∀ a b : Fin 16, ((a.val%4:ℕ):ZMod 4)=((b.val%4:ℕ):ZMod 4) → ((a.val/4:ℕ):ZMod 4)=((b.val/4:ℕ):ZMod 4) → a=b := by decide +kernel
theorem tail_injective (p : Plane) : Function.Injective (tail p) := by
  intro a b h
  exact two_digits_injective a b (congrFun h 4) (congrFun h 5)
theorem tail_in_W (p : Plane) (z : Fin 16) : inW (tail p z) := by constructor <;> rfl
theorem digits_even : ∀ z : Fin 16, (((z.val%4:ℕ):ZMod 4).val%2=0 ∧ ((z.val/4:ℕ):ZMod 4).val%2=0) ↔ evenIndex z := by decide +kernel
theorem tail_even (p : Plane) (z : Fin 16) : evenTail (tail p z) ↔ evenIndex z := digits_even z
theorem evenCode_injective : Function.Injective evenCode := by decide +kernel
theorem evenCode_range : ∀ z, evenIndex z ↔ ∃ i, evenCode i=z := by decide +kernel
theorem even_tail_reduction : ∀ p i, tail p (evenCode i)=tail (binaryPlane (reducePlane p)) (evenCode i) := by decide +kernel
'''
write('FiniteFacts',s)
s=pre(*[f'RequestProject.Parshin.DepthTwoPacket.Certificates.Part{b}'for b in range(36)])
for name,prop in [('u_counts','uCount p=2'),('short_vectors','∀ c, inW (span p c) → evenTail (span p c)'),('small_counts','∀ b, smallCount p b ≤ 2'),('signatures','signature p=stamp p')]:
 prefix={'u_counts':'u_count','short_vectors':'short','small_counts':'small','signatures':'signature'}[name]
 s+=f'theorem {name} (p : Index) : {prop} := by\n  rw [← reassemble p]\n  generalize hb : block p=b\n  fin_cases b\n'
 for b in range(36):s+=f'  · exact {prefix}_{b} (offset p)\n'
write('Certificates',s)
print('Generated 576 actual bases, 36 certificate blocks; signatures distinct')
# A single local order-six control, not a global monodromy tuple.
permsrc={int(k):int(v)for k,v in d['permutation'].items()};lookup={old:i for i,old in enumerate(ids)}
perm=[lookup[permsrc[old]]for old in ids];inverse=[perm.index(i)for i in range(576)]
remaining=set(range(576));cycles=[]
while remaining:
 st=min(remaining);cy=[st];x=perm[st]
 while x!=st:cy.append(x);x=perm[x]
 remaining-=set(cy);cycles.append(cy)
cycles.sort(key=lambda x:(len(x),x[0]));labels=[0]*576;paths=[0]*576
for j,cy in enumerate(cycles):
 for k,x in enumerate(cy):labels[x]=j;paths[x]=k
s=pre('RequestProject.Parshin.DepthTwoPacket.Module','RequestProject.Parshin.SwitchLineThickness.OrbitCertificate')
s+='''def G (v : V) : V := ![v 0,v 1,v 2,v 3,-v 5,v 4+v 5]
def Ginv (v : V) : V := ![v 0,v 1,v 2,v 3,v 4+v 5,-v 4]
theorem G_left (v : V) : Ginv (G v)=v := by funext i; fin_cases i <;> simp [G,Ginv]
theorem G_right (v : V) : G (Ginv v)=v := by funext i; fin_cases i <;> simp [G,Ginv]
def ambientAction : Equiv.Perm V := ⟨G,Ginv,G_left,G_right⟩
theorem G_symplectic (x y : V) : pair (G x) (G y)=pair x y := by simp only [pair,G,Matrix.cons_val_zero,Matrix.cons_val_one]; simp [pair,G]; ring
theorem G_fixed_U (i : Fin 16) : G (u i)=u i := by funext k; fin_cases k <;> simp [G,u]
'''
s+='def perm : Index → Index := '+vec(perm)+'\n'
s+='def inverse : Index → Index := '+vec(inverse)+'\n'
s+='def label : Index → Fin 144 := '+vec(labels)+'\n'
s+='def root : Fin 144 → Index := '+vec([cy[0]for cy in cycles])+'\n'
s+='def pathLength : Index → ℕ := '+vec(paths)+'\n'
s+='''theorem perm_left : ∀ p, inverse (perm p)=p := by decide +kernel
theorem perm_right : ∀ p, perm (inverse p)=p := by decide +kernel
def localAction : Equiv.Perm Index := ⟨perm,inverse,perm_left,perm_right⟩
theorem generator_images : ∀ p r, member (perm p) (G (rows p r))=true := by decide +kernel
theorem labels_preserved : ∀ p, label (perm p)=label p := by decide +kernel
theorem root_label : ∀ r, label (root r)=r := by decide +kernel
def localRun : ℕ → Index → Index
 | 0,p => p
 | n+1,p => localRun n (perm p)
theorem actual_words : ∀ p, localRun (pathLength p) (root (label p))=p := by decide +kernel
theorem cell_counts : ∀ r : Fin 144, (Finset.univ.filter (fun p => label p=r)).card=if r.val<96 then 3 else 6 := by decide +kernel
theorem order_six : ∀ p, localRun 6 p=p := by decide +kernel
theorem no_fixed_kernel : ∀ p, perm p ≠ p := by decide +kernel
theorem period_three_count : (Finset.univ.filter (fun p => localRun 3 p=p)).card=288 := by decide +kernel
'''
write('LocalData',s)
