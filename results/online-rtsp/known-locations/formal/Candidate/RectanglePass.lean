import Candidate.TimeTable
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

inductive Sheet
| stop (p x : Option Trial)
| split (axis : Bool) (l r : Sheet)

def Box.lower (t : Box) (d : Bool) :=
  if d then Box.mk t.p t.P t.l ((t.l+t.h)/2) else Box.mk t.p ((t.p+t.P)/2) t.l t.h
def Box.upper (t : Box) (d : Bool) :=
  if d then Box.mk t.p t.P ((t.l+t.h)/2) t.h else Box.mk ((t.p+t.P)/2) t.P t.l t.h

def checkSide (i : Nat) (t : Box) (tag : Bool) : Option Trial → Bool
  | none => if tag then decide (t.P≤t.l) else decide (t.h≤t.p)
  | some z => examine ⟨t,i,tag⟩ z

def Sheet.valid (i : Nat) (t : Box) : Sheet → Bool
  | .stop a b =>
    belongs i t && (a.isSome || b.isSome) && checkSide i t false a && checkSide i t true b
  | .split d l r => l.valid i (t.lower d) && r.valid i (t.upper d)

theorem Covers.halves (h : Covers t p X) (d : Bool) :
    Covers (t.lower d) p X ∨ Covers (t.upper d) p X := by
  cases d
  · by_cases q : M*p≤(((t.p+t.P)/2:Int):Rat)
    · exact .inl ⟨h.p₀,q,h.x₀,h.x₁⟩
    · exact .inr ⟨by change (((t.p+t.P)/2:Int):Rat)≤M*p;grind,h.p₁,h.x₀,h.x₁⟩
  · by_cases q : M*X≤(((t.l+t.h)/2:Int):Rat)
    · exact .inl ⟨h.p₀,h.p₁,h.x₀,q⟩
    · exact .inr ⟨h.p₀,h.p₁,by change (((t.l+t.h)/2:Int):Rat)≤M*X;grind,h.x₁⟩

theorem Sheet.stops {v : Sheet} (a : Covers t p X) (r : Region p X)
    (test : v.valid i t=true) : ¬Failure p X 0 0 := by
  induction v generalizing t with
  | split d l w il iw =>
    simp only [valid,Bool.and_eq_true] at test
    rcases a.halves d with g|g
    · exact il g test.1
    · exact iw g test.2
  | stop u w =>
    simp only [valid,Bool.and_eq_true] at test
    obtain ⟨⟨⟨e,f⟩,l⟩,h⟩ := test
    cases u <;> cases w
    · contradiction
    · have c : t.h≤t.p := of_decide_eq_true l
      have k : X≤p := Rat.le_of_mul_le_mul_left
        (Rat.le_trans a.x₁ (Rat.le_trans (Rat.intCast_le_intCast.mpr c) a.p₀)) scale_pos
      exact excluded a e r (tag:=true) k h
    · have c : t.P≤t.l := of_decide_eq_true h
      have k : p≤X := Rat.le_of_mul_le_mul_left
        (Rat.le_trans a.p₁ (Rat.le_trans (Rat.intCast_le_intCast.mpr c) a.x₀)) scale_pos
      exact excluded a e r (tag:=false) k l
    · by_cases p0 : p≤X
      · exact excluded a e r (tag:=false) p0 l
      · exact excluded a e r (tag:=true) (by change X≤p;grind) h

def origin (i j : Nat) : Box := ⟨sideP j,sideP (j+1),sideX i,sideX (i+1)⟩
def AllCovered (table : Nat → Nat → Sheet) :=
  ∀ i j,i<5 → j<4 → (table i j).valid i (origin i j)=true

theorem subinterval (v : Nat → Int) (n : Nat) (left : (v 0:Rat)≤x)
    (right : x≤(v n:Rat)) (pos : 0<n) :
    ∃ k, k<n ∧ (v k:Rat)≤x ∧ x≤(v (k+1):Rat) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases e : (v n:Rat)≤x
    · exact ⟨n,Nat.lt_succ_self _,e,right⟩
    · have m : 0<n := by
        by_cases u : n=0
        · subst n;contradiction
        · omega
      obtain ⟨k,i,b,c⟩ := ih (by grind) m
      exact ⟨k,by omega,b,c⟩

theorem no_failure {table : Nat → Nat → Sheet} (f : AllCovered table) (a : Region p X) :
    ¬Failure p X 0 0 := by
  have ⟨g,k,l,b⟩ := a
  have m : M=102943948800 := by decide +kernel
  obtain ⟨i,u,j,v⟩ := subinterval sideX 5 (x:=M*X)
    (by rw [m,show (sideX 0:Rat)=5147197440 by decide +kernel];grind)
    (by rw [m,show (sideX 5:Rat)=66913566720 by decide +kernel];grind) (by decide)
  obtain ⟨h,h0,k0,k1⟩ := subinterval sideP 4 (x:=M*p)
    (by rw [m,show (sideP 0:Rat)=0 by decide +kernel];grind)
    (by rw [m,show (sideP 4:Rat)=28824305664 by decide +kernel];grind) (by decide)
  exact Sheet.stops (t:=origin i h) ⟨k0,k1,j,v⟩ a (f i h u h0)

end OnlineRTSP.HeadRule

