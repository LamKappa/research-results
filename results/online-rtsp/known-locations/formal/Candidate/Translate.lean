import Candidate.Enforce

namespace OnlineRTSP.Deterministic

def ix (n : Nat) : Index := ⟨n%4,by omega⟩
theorem ix_ok {i : Nat} (h : i < 4) : (ix i).val = i := Nat.mod_eq_of_lt h

def codeShares (x : Nat) : Point :=
  quad ((f0 x:Rat)/40) ((f1 x:Rat)/40) ((f2 x:Rat)/40) ((f3 x:Rat)/40)
def quota (x : Nat) := (f3 x:Rat)/40
def gamma (x : Nat) := (22+(f2 x:Rat))/20
def stampRate (x : Nat) := (rate x:Rat)/1000000

def lowerTicket (r : Request) (x : Nat) : Ticket :=
  let i := ix (f0 x)
  match kind x with
  | 0 => .plain
  | 1 => .oldBound
  | 2 => .reserveBound
  | 3 => .cap i
  | 4 => .absent i
  | 5 => .liveCap i
  | 6 => .child i
  | 7 => .bulk false (codeShares x)
  | 8 => .bulk true (codeShares x)
  | 9 => .keep r.wide (fun j => stripes x j.val == 1) (codeShares x)
  | _ => .mix r.wide (decide (12 ≤ kind x)) (f0 x) (ix (f1 x)) (quota x) (gamma x)
      (kind x % 2 == 0)

def highTable (wide : Bool) (tag : Nat) : List Row :=
  if tag=15 then oldRows else if tag=16 then narrow else mainRows wide

def upperTicket (r : Request) (x : Nat) : Ticket :=
  let k := kind x
  let i := ix (f0 x)
  if k=20 then .measured i (quota x)
  else if 21 ≤ k ∧ k ≤ 24 then
    .stamp (if 23 ≤ k then narrow else mainRows r.wide) i (quota x) (stampRate x) (k%2==0)
  else
    let t := if 25 ≤ k then k-11 else k
    let j := if 18 ≤ t then ix (f1 x) else i
    .openAt (highTable r.wide t) i j (quota x) (t==17 || t==19) (decide (25 ≤ k))

def translate (r : Request) (x : Nat) : Ticket :=
  if kind x ≤ 13 then lowerTicket r x else upperTicket r x

def Slim (r : Request) :=
  r.menu.ask ≤ 3 ∧ ∀ i, r.child=some i → i < 4

theorem request_slim {w : Index} {g : Gate} {wide single : Bool}
    (ask : (chosenMenu g single).ask ≤ 3) : Slim (request w.val wide g single) := by
  refine ⟨ask,?_⟩
  intro i h
  have h4 : w.val < 4 := w.isLt
  cases g <;> cases single <;> simp [request] at h <;> grind

theorem quota_pos {x : Nat} (h : 0 < f3 x) : 0 < quota x := by
  have v := Rat.natCast_pos.mpr h
  unfold quota
  grind

theorem main_legal (wide : Bool) : mainRows wide ∈ priceTables := by
  cases wide <;> simp [mainRows,priceTables]
theorem high_legal (wide : Bool) (tag : Nat) : highTable wide tag ∈ priceTables := by
  unfold highTable
  split
  · simp [priceTables]
  split
  · simp [priceTables]
  · exact main_legal wide

theorem lower_available {r : Request} {o : List Nat} {x : Nat}
    (small : Slim r) (v : allowedTag r o x = true) : available r o (lowerTicket r x) := by
  unfold lowerTicket
  dsimp only
  split <;> try trivial
  · rename_i e
    simp [allowedTag,e] at v
    have b := small.1
    change (ix (f0 x)).val < r.menu.ask ∧ (ix (f0 x)).val ∉ o
    rw [ix_ok (by omega)]
    exact v
  · rename_i e
    simp [allowedTag,e] at v
    change r.child = some (ix (f0 x)).val
    rw [ix_ok (small.2 _ v)]
    exact v

theorem upper_facts {r : Request} {o : List Nat} {x : Nat}
    (k : 13 < kind x) (v : allowedTag r o x = true) :
    0 < f3 x ∧ f0 x ∈ o ∧
      (21 ≤ kind x ∧ kind x ≤ 24 → kind x%2=0 → o.getLast?=some (f0 x)) := by
  simp only [allowedTag,show ¬kind x < 3 by omega,show kind x ≠ 3 by omega,
    show kind x ≠ 4 by omega,show kind x ≠ 5 by omega,show kind x ≠ 6 by omega,
    show ¬kind x ≤ 9 by omega,show ¬kind x ≤ 13 by omega,ite_false,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at v
  exact ⟨v.1.1.1,v.1.2,by grind⟩

theorem translated {r : Request} {o : List Nat} {x : Nat}
    (small : Slim r) (order : Reachable r.menu.ask o)
    (v : allowedTag r o x = true) : available r o (translate r x) := by
  unfold translate
  split
  · exact lower_available small v
  · rename_i k
    obtain ⟨nn,mem,last⟩ := upper_facts (by omega) v
    have b := order.2 _ mem
    have ask := small.1
    have e : (ix (f0 x)).val=f0 x := ix_ok (by omega)
    have m : (ix (f0 x)).val ∈ o := by rwa [e]
    unfold upperTicket
    dsimp only
    split
    · exact m
    split
    · rename_i stamp
      refine ⟨m,quota_pos nn,?_,?_,?_⟩
      · split
        · simp [priceTables]
        · exact main_legal ..
      · have := Rat.natCast_nonneg (a:=rate x)
        unfold stampRate;grind
      · intro isLast
        rw [e];exact last stamp (beq_iff_eq.mp isLast)
    · exact ⟨m,quota_pos nn,high_legal ..⟩

end OnlineRTSP.Deterministic
