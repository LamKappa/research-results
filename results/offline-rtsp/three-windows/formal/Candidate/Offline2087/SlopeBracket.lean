import Candidate.Offline2087.SlopeSigns

namespace Offline2087.Parametric
open OnlineRTSP Growth
def alpha (n j : Nat) := (j:Rat)/n
theorem alpha_unit {d : Nat} (p : 0<d) (j : Nat) (m : j≤d) : unit (alpha d j) := by
  have a := Rat.natCast_pos.mpr p
  have e : alpha d j * d = (j:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt a)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ a
  · rw [Rat.zero_mul,e];exact Rat.natCast_nonneg
  · rw [Rat.one_mul,e];exact Rat.natCast_le_natCast.mpr m

theorem sample_blend {M : Nat} (u : 0<M) (l r j : Nat) (p : l<r) :
    sample M (l+j)=blend (alpha (r-l) j) (sample M l) (sample M r) := by
  have m : 0<(M:Rat) := Rat.natCast_pos.mpr u
  let t := alpha (r-l) j
  have a : t*((r-l:Nat):Rat)=(j:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
  have q := congrArg (fun x : Nat => (x:Rat)) (Nat.sub_add_cancel (show l≤r by omega))
  rw [Rat.natCast_add] at q
  have b : t*(r:Rat)-t*l=j := by rw [←q];grind
  have tr := congrArg (fun v : Rat => v*M) b
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos m m) <;>
    rw [blend_scale,sample_mul u,sample_mul u,sample_mul u,Rat.natCast_add] <;>
    unfold blend <;> dsimp only [t] at * <;> grind

/-- This search uses only the two end values of *one* affine test.
It never runs the prize growth while searching for its sign boundary. -/
def moved (n : Nat) (a b : Rat) (j : Nat) :=
  bit a != bit (blend (alpha n j) a b)
def boundary (n : Nat) (w : Rat×Rat) := Polytope.binaryMin (moved n w.1 w.2) n

theorem straddle {d : Nat} {a b : Rat} (p : 0<d) (e : bit a≠bit b) :
    let k := boundary d (a,b)
    0<k ∧ k≤d ∧ bit a=bit (blend (alpha d (k-1)) a b) ∧
      bit b=bit (blend (alpha d k) a b) := by
  have lo : moved d a b 0=false := by
    have z : alpha d 0=0 := by rw [alpha,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul]
    rw [moved,z,show blend 0 a b=a by unfold blend;grind];simp
  have hi : moved d a b d=true := by
    have k : alpha d d=1 := by
      rw [alpha,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p))]
    rw [moved,k,show blend 1 a b=b by unfold blend;grind];simp [e]
  obtain ⟨f,g,s,t⟩ := adjacent _ _ lo hi
  simp only [moved] at f g
  have first : ∀ u v : Bool, (u != v)=false → u=v := by decide
  have last : ∀ u v z : Bool, u≠v → (u != z)=true → v=z := by decide
  exact ⟨s,t,first _ _ f,last _ _ _ e g⟩

abbrev Reply := Bool × List Rat
abbrev Record := Nat × Reply
abbrev Range := Record × Record
def packet (run : Nat → Reply) (j : Nat) : Record := (j,run j)
def interval (run : Nat → Reply) (i j : Nat) : Range := (packet run i,packet run j)
def marks (u : Range) := (first u.1.2.2 u.2.2.2).getD (0,0)
def stepSize (u : Range) := boundary (u.2.1-u.1.1) (marks u)
def left (u : Range) := u.1.1+(stepSize u-1)
def right (u : Range) := u.1.1+stepSize u
def small (u : Range) := decide (u.2.1≤u.1.1+1)
def keep (s : Range) (l r : Record) :=
  if l.2.1 then (s.1,l) else if r.2.1 then (l,r) else (r,s.2)
def jump (run : Nat → Reply) (s : Range) :=
  if small s then s else keep s (packet run (left s)) (packet run (right s))
def priority (s : Range) := common s.1.2.2 s.2.2.2

structure Program (run : Nat → Reply) (n : Nat) : Prop where
  interpolation : ∀ l r, l<r → ∀ j, j≤r-l →
    Trace (alpha (r-l) j) (run l).2 (run r).2 (run (l+j)).2
  determined : ∀ l r, signs (run l).2=signs (run r).2 → (run l).1=(run r).1
  size : ∀ j, (run j).2.length ≤ n

def Valid (run : Nat → Reply) (N : Nat) (s : Range) :=
  s=interval run s.1.1 s.2.1 ∧ s.1.1<s.2.1 ∧ s.2.1≤N ∧
    s.1.2.1=false ∧ s.2.2.1=true

variable {run : Nat → Reply} {n N l r : Nat} {s : Range}
theorem interval_ok (lt : l<r) (hi : r≤N) (a : (run l).1=false) (b : (run r).1=true) :
    Valid run N (interval run l r) := ⟨rfl,lt,hi,a,b⟩
theorem Valid.endpoints (v : Valid run N s) :
    (run s.1.1).1=false ∧ (run s.2.1).1=true := by
  have h := v.1
  have p := congrArg (fun x : Range => x.1.2.1) h
  have q := congrArg (fun x : Range => x.2.2.1) h
  exact ⟨p.symm.trans v.2.2.2.1,q.symm.trans v.2.2.2.2⟩

theorem Program.crossing (a : Program run n) (lt : l<r)
    (low : (run l).1=false) (high : (run r).1=true) :
    let s := interval run l r
    let p := left s
    let q := right s
    l≤p ∧ p+1=q ∧ q≤r ∧
    priority s < priority (interval run l p) ∧
    priority s < priority (interval run q r) := by
  have prop : signs (run l).2≠signs (run r).2 := by
    intro h;have := a.determined l r h;grind
  obtain ⟨x,y,g,h⟩ := (a.interpolation l r lt 0 (Nat.zero_le _)).witness prop
  have d : 0<r-l := by omega
  let k := boundary (r-l) (x,y)
  obtain ⟨p,b,u,w⟩ := straddle d h
  have pa : 0<k := p
  have pb : k≤r-l := b
  have c : stepSize (interval run l r)=k := by
    unfold stepSize marks interval packet
    dsimp only
    rw [g];rfl
  dsimp only [left,right]
  rw [c]
  change l ≤ l+(k-1) ∧ l+(k-1)+1=l+k ∧ l+k≤r ∧ _
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · exact ((a.interpolation l r lt (k-1) (by omega)).longer
      (alpha_unit d _ (by omega)) g).1 u
  · exact ((a.interpolation l r lt k pb).longer (alpha_unit d k pb) g).2 w
end Offline2087.Parametric
