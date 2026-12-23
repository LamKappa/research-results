import Candidate.Routing

namespace OnlineRTSP.Deterministic

/-- An observation menu and the status information available at its decision.
    A merged child is allowed only on the second branch of a genuine fork. -/
structure Request where
  menu : Menu
  heads : Nat
  child : Option Nat
  wide : Bool

def request (w : Nat) (wide : Bool) (g : Gate) (one : Bool) : Request :=
  ⟨chosenMenu g one,countLimit w g one,
    match g, one with | .fork _ _,false => some w | _,_ => none,wide⟩

def gateRequests (w : Nat) (wide : Bool) (g : Gate) : List Request :=
  match g with
  | .plain _ => [request w wide g false]
  | .fork _ _ => [request w wide g true,request w wide g false]

theorem request_member (w : Nat) (wide : Bool) (g : Gate) (one : Bool) :
    request w wide g one ∈ gateRequests w wide g := by
  cases g <;> cases one <;> simp [gateRequests,request,chosenMenu,countLimit]

def modeRequests (w : Nat) (wide : Bool) : Modes → List Request
  | .whole a => gateRequests w wide a
  | .slack a b => gateRequests w wide a ++ gateRequests w wide b
  | .work a b c => gateRequests w wide a ++ gateRequests w wide b ++ gateRequests w wide c

theorem mode_member (w : Nat) (wide : Bool) (m : Modes) (one : Bool) (sigma A : Rat) :
    request w wide (modeAt sigma A m).2 one ∈ modeRequests w wide m := by
  cases m with
  | whole p => exact request_member .. 
  | slack b c =>
    rw [modeAt,modeRequests]
    split
    · exact List.mem_append.mpr (.inl (request_member ..))
    · exact List.mem_append.mpr (.inr (request_member ..))
  | work a b c =>
    rw [modeAt,modeRequests]
    split
    · split
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (request_member ..))))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (request_member ..))))
    · exact List.mem_append.mpr (.inr (request_member ..))

def requests (w : Nat) : Tree → List Request
  | .leaf p => modeRequests w p.wide p.mode
  | .time l r | .edge _ _ l r => requests w l ++ requests w r

theorem request_scope {w : Nat} {s : Span} {b : Simplex} {c : Cell} {u : Tree}
    (mem : c ∈ u.boxes s b) (one : Bool) (sigma A : Rat) :
    request w c.target.wide (modeAt sigma A c.target.mode).2 one ∈ requests w u := by
  induction u generalizing s b with
  | leaf p =>
    rw [Tree.boxes,List.mem_singleton] at mem
    subst c
    exact mode_member ..
  | time l r ih jh =>
    rw [Tree.boxes,List.mem_append] at mem
    rw [requests,List.mem_append]
    rcases mem with h|h
    · exact .inl (ih h)
    · exact .inr (jh h)
  | edge i j l r ih jh =>
    rw [Tree.boxes,List.mem_append] at mem
    rw [requests,List.mem_append]
    rcases mem with h|h
    · exact .inl (ih h)
    · exact .inr (jh h)

def activeRequest (w : Nat) (c : Cell) (one : Bool) (sigma A : Rat) : Request :=
  request w c.target.wide (modeAt sigma A c.target.mode).2 one

theorem available_at {m : Point} (h : Ordered m) {x : Rat} (lo : 0 ≤ x) (hi : x ≤ 45/100)
    {q : Cell × Point} (p : pickCell x m = some q)
    (single : Bool) (sigma A : Rat) :
    ∃ z ∈ bands (active m),
      activeRequest (active m).val q.1 single sigma A ∈ requests (active m).val z.branch := by
  obtain ⟨z,c,k,mz,bs, _⟩ := pickCell_spec h x lo hi
  obtain rfl := Option.some.inj (p.symm.trans k)
  exact ⟨z,mz,request_scope bs single sigma A⟩

end OnlineRTSP.Deterministic
