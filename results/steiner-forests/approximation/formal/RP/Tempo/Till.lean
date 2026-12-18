import RP.Tempo.Auction
namespace Tempo.Auction
open R85 Finset Function Rates Rates.Desk
variable {T B : Type} [DecidableEq T] [QCode T] {m : Scale} {d : Desk T} {c : Chart}
    {b : Server T B} {v : T → ℚ} {u : ℚ}
    {n N : ℕ} {l : List (T × ℚ)} {h : Buffer T B}


def InTable (c : Chart) (m : Scale) (d : Desk T) (n : ℕ) (l : List (T × ℚ)) :=
  l.length ≤ d.size ∧ ∀ a ∈ l,a.1 ∈ d.keys ∧ c.covers m n a.2
def CanBuy (c : Chart) (m : Scale) (d : Desk T) (b : Server T B) (n : ℕ)
    (w : Trade T B) := ∃ l,InTable c m d n l ∧ response d b l=some w
def Stocked (c : Chart) (m : Scale) (d : Desk T) (b : Server T B) (n : ℕ)
    (h : Buffer T B) :=
  h.seen ≤ n ∧ InTable c m d n h.tab ∧ h.bought.length ≤ n ∧
    ∀ w ∈ h.bought,CanBuy c m d b n w

omit [DecidableEq T] [QCode T] in
theorem InTable.extend (e : InTable c m d n l) (hn : n≤N) : InTable c m d N l :=
  ⟨e.1,fun a ha => ⟨(e.2 a ha).1,(e.2 a ha).2.more hn⟩⟩

omit [DecidableEq T] in
theorem InTable.packed (e : ∀ i,c.covers m n (v i)) :
    InTable c m d n (pack d.keys.serial v) := by
  refine ⟨?_,?_⟩
  · rw [pack,List.length_map,length_serial];exact le_rfl
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact ⟨mem_serial.mp hi,e _⟩

omit [QCode T] in
theorem InTable.read (e : InTable c m d n l) (i : T) : c.covers m n (Desk.read l i) := by
  rw [get_price]
  rcases by_entry (fun _ => 0) l i with h|⟨a,ha,h⟩
  · rw [h];exact Chart.covers.zero c m n 
  rw [h];exact (e.2 a ha).2

omit [QCode T] in
theorem Stocked.extend (e : Stocked c m d b n h) (hn : n≤N) : Stocked c m d b N h := by
  refine ⟨e.1.trans hn,e.2.1.extend hn,e.2.2.1.trans hn,?_⟩
  intro w hw
  obtain ⟨l,he,hb⟩ := e.2.2.2 w hw
  exact ⟨l,he.extend hn,hb⟩

theorem Stocked.step (e : Stocked c m d b n h) (g : Anchored c m d) :
    Stocked c m d b (n+1) (change d b h) := by
  have hv := e.extend (Nat.le_succ _)
  rw [by_case]
  split
  next =>
    cases ht : response d b h.tab with
    | none =>
      exact ⟨Nat.succ_le_succ e.1, InTable.packed (v:=d.grow (read h.tab)
        (d.setRate (b.level (prices d h.tab)))) (fun i => grid_up g (e.2.1.read i) _ i),
        hv.2.2⟩
    | some w =>
      refine ⟨hv.1,InTable.packed (grid_down g e.2.1.read w),
        Nat.succ_le_succ e.2.2.1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_,hv.2.1,ht⟩
      exact hv.2.2.2 _ hy
  exact hv

theorem stocked (g : Anchored c m d) (b : Server T B) (n : ℕ) :
    Stocked c m d b n ((change d b)^[n] (init T B)) := by
  induction n with
  | zero => exact ⟨le_rfl,⟨Nat.zero_le _,fun _ h => nomatch h⟩,le_rfl,fun _ h => nomatch h⟩
  | succ n ih => rw [iterate_succ_apply'];exact ih.step g

end Tempo.Auction
