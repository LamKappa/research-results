import Candidate.CashFixed
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {s : Option Index}

set_option maxHeartbeats 25000
theorem on_grid (t : Option Index → Rat) (clk : Rat) (x : Request)
    (o : List Nat) (p q : Cash) (small : Slim x) (visible : Reachable x.menu.ask o)
    (both : ∀ i : Index, i.val∈o → t (some i)≤clk →
      p.live i=q.live i ∧ ∀ j : Index, j.val∈heard i.val o → p.live j=q.live j)
    (apt : s∈timetable o) (known : t s≤clk) :
    localCash p s=localCash q s ∧ readStop o p s=readStop o q s := by
  cases s with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    have mem : i.val∈o := by
      obtain ⟨k,h,e⟩ := List.mem_map.mp ((List.mem_cons.mp apt).resolve_left (by simp))
      obtain rfl := Option.some.inj e
      rw [ix_ok (after_in_range small visible h)];exact h
    obtain ⟨a,b⟩ := both i mem known
    exact ⟨a,subtotal_agrees (o:=heard i.val o) (p:=p) (p':=q) b⟩

theorem no_future (l : List Action) (p q : Cash) (z : Record16) (c : Halves) (o : List Nat)
    (old : p.old=q.old) (res : p.reserve=q.reserve)
    (cost : localCash p s=localCash q s ∧ readStop o p s=readStop o q s) :
    trialHere z p c l o s=trialHere z q c l o s := by
  rw [trialHere,trialHere,cost.1,cost.2,old,res]

theorem agree_all (t : Option Index → Rat) (clk : Rat) (x : Request)
    (o : List Nat) (p q : Cash) (small : Slim x) (visible : Reachable x.menu.ask o)
    (bill : ∀ i : Index,t (some i)≤clk → p.live i=q.live i)
    (arr : ∀ i : Index,i.val∈o → ∀ j : Index,j.val∈heard i.val o → t (some j)≤t (some i))
    (apt : s∈timetable o) (known : t s≤clk) :
    localCash p s=localCash q s ∧ readStop o p s=readStop o q s :=
  on_grid t clk x o p q small visible
    (fun i mem k => ⟨bill i k,fun j h => bill j (Rat.le_trans (arr i mem j h) k)⟩) apt known

end OnlineRTSP.Advance.Dock
