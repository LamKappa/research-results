import RP.SF165.Rate.Mixed

/-! A board contains price-only bounds. It is formed before choosing the action.
Each field has a common linear interpolation on a price triangle. -/
namespace R65.Rate
open Cfg

structure Point where
  s : ℚ
  f : ℚ

structure Board extends Point where
  one : ℚ
  two : ℚ
  relief : ℚ
  normal : Bool → ℚ
  pureFee : Bool → Cut → ℚ
  pair : Bool → Bool → ℚ
  triple : ℚ
  extra : ℚ

def normalJ (double : Bool) : ℚ := if double then 2 else 1

def guard (k : Kind) (h : ℚ) (ignore : Bool) (p : Point) : Board :=
  ⟨p,min p.s 1,min p.s 2,
   if k.pr && !ignore then (1-o)*(p.s-R*p.f) else 0,
   fun db => normMax p.s p.f (normalJ db), pureMax k p.s p.f h,
   pairMax p.s p.f k.pr, tripleCost p.s, extraCost p.s⟩

def Point.avg (m : W3) (p : Three Point) : Point :=
  ⟨m.avg (fun i => (p i).s),m.avg (fun i => (p i).f)⟩

def Board.avg (m : W3) (B : Three Board) : Board :=
  ⟨Point.avg m (fun i => (B i).toPoint),
   m.avg (fun i => (B i).one),m.avg (fun i => (B i).two),m.avg (fun i => (B i).relief),
   fun db => m.avg (fun i => (B i).normal db),
   fun sc j => m.avg (fun i => (B i).pureFee sc j),
   fun wide src => m.avg (fun i => (B i).pair wide src),
   m.avg (fun i => (B i).triple),m.avg (fun i => (B i).extra)⟩

def Lengths.avg (m : W3) (l : Three Lengths) : Lengths :=
  ⟨m.avg (fun i => (l i).alt),m.avg (fun i => (l i).st),
   m.avg (fun i => (l i).on),m.avg (fun i => (l i).lift)⟩

def Body.avg (m : W3) (a : Three Body) : Body :=
  ⟨m.avg (fun i => (a i).v),m.avg (fun i => (a i).vt),
   m.avg (fun i => (a i).K),m.avg (fun i => (a i).D),
   m.avg (fun i => (a i).N),fun t => Lengths.avg m (fun i => (a i).time t),
   fun r => Plan.avg m (fun i => (a i).plan r)⟩

def branches (g : Signal) : List Branch :=
  if g.send then
    [⟨false,0,false⟩,⟨false,0,true⟩,⟨false,1,false⟩,⟨false,1,true⟩,⟨false,2,false⟩,⟨false,2,true⟩,
     ⟨true,0,false⟩,⟨true,0,true⟩,⟨true,1,false⟩,⟨true,1,true⟩,⟨true,2,false⟩,⟨true,2,true⟩]
  else [⟨false,0,false⟩,⟨false,0,true⟩,⟨true,0,false⟩,⟨true,0,true⟩]

def flexible (k : Kind) (miss : Bool) := k == .priority && !miss

def within (g : Signal) (b : Branch) (l : Lengths) :=
  0 ≤ l.alt ∧ l.alt ≤ (if b.mode = 2 then g.allow else 0) ∧
  0 ≤ l.st ∧ l.st ≤ (if b.timing then β else β+t-active) ∧
  0 ≤ l.on ∧ l.on ≤ (if b.timing then t else active) ∧
  0 ≤ l.lift ∧ l.lift ≤ (if b.timing then o-t else 0)
instance (g : Signal) (b : Branch) (l : Lengths) : Decidable (within g b l) := by
  unfold within; infer_instance

def timed (k : Kind) (miss : Bool) (g : Signal) (x : Body) :=
  flexible k miss = true → ∀ b ∈ branches g, within g b (x.time b)
instance (k : Kind) (miss : Bool) (g : Signal) (x : Body) : Decidable (timed k miss g x) := by
  unfold timed; infer_instance

end R65.Rate
