import RP.Tempo.Tariffs
namespace Tempo.Auction
open R85 Finset Function Rates Rates.Desk
variable {T B : Type} [DecidableEq T] [QCode T] {m : Scale} {d : Desk T} {c : Chart}
    {b : Server T B} {v : T → ℚ} {u : ℚ}
    {n N : ℕ} {l : List (T × ℚ)} {h : Buffer T B}


def prices (d : Desk T) (l : List (T × ℚ)) := d.publicAt (read l)
def response (d : Desk T) (b : Server T B) (l : List (T × ℚ)) := b.test (prices d l)

def change (d : Desk T) (b : Server T B) (h : Buffer T B) :=
  d.next (d.update b) d.keys.serial h

def raise (d : Desk T) (b : Server T B) (h : Buffer T B) : Buffer T B :=
  ⟨h.seen+1,pack d.keys.serial (d.grow (read h.tab) (d.setRate (b.level (prices d h.tab)))),h.bought⟩
def buy (d : Desk T) (h : Buffer T B) (w : Trade T B) : Buffer T B :=
  ⟨h.seen,pack d.keys.serial (d.lower (read h.tab) w),w::h.bought⟩

theorem by_case (d : Desk T) (b : Server T B) (h : Buffer T B) :
    change d b h=if h.seen<d.rounds then
      match response d b h.tab with
      | none => raise d b h
      | some w => buy d h w
    else h := by
  simp only [change,Desk.next,Desk.act,Desk.update,request,Buffer.expand,response,prices]
  split
  · cases b.test (d.publicAt (read h.tab)) <;> rfl
  rfl

theorem by_count (d : Desk T) (b : Server T B) (n : ℕ) (h : Buffer T B) :
    (change d b)^[n] h=d.loop (d.update b) d.keys.serial n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply,ih,loop_serial];rfl

structure Anchored (c : Chart) (m : Scale) (d : Desk T) : Prop where
  top : c.accepts m Rates.J
  unit : c.accepts m d.step
  change : c.accepts m (d.step*Rates.ε)

omit [DecidableEq T] [QCode T] in
theorem grid_add (g : Anchored c m d) (v : T → ℚ) (i : T) (e : m=.limbs) :
    OnGrid c.den (d.step*d.setRate v i) := by
  unfold setRate
  split
  · exact (g.change e).exact
  unfold trim
  rcases max_choice 0 (((v i/Rates.ε).floor:ℚ)*Rates.ε) with h|h
  · rw [h,mul_zero];apply OnGrid.zero
  rw [h]
  obtain ⟨a,ha⟩ := (g.change e).exact
  refine ⟨(v i/Rates.ε).floor*a,?_⟩
  rw [Int.cast_mul,← ha];ring

omit [DecidableEq T] [QCode T] in
theorem grid_up (g : Anchored c m d) (h : c.covers m n u) (v : T → ℚ) (i : T) :
    c.covers m (n+1) (min Rates.J (u+d.step*d.setRate v i)) := by
  have h1 : 0 ≤ d.setRate v i := by
    rw [setRate]; split
    · exact Rates.eps_pos.le
    exact le_max_left ..
  have he := mul_nonneg d.step_pos.le h1
  intro e
  rcases min_choice Rates.J (u+d.step*d.setRate v i) with ht|ht
  · rw [ht];exact (g.top.one.more (by omega : 1≤n+1)) e
  have hh : |Rates.J|≤(n+1:ℕ)*(2:ℚ)^c.bits :=
    (g.top.one.more (by omega : 1≤n+1) e).2
  have hx := abs_le.mp (h.more (Nat.le_succ _) e).2
  have hk := min_le_left Rates.J (u+d.step*d.setRate v i)
  rw [ht] at hk ⊢
  exact ⟨(h e).1.add (grid_add g v i e),
    abs_le.mpr ⟨hx.1.trans (le_add_of_nonneg_right he),hk.trans ((le_abs_self _).trans hh)⟩⟩

omit [QCode T] in
theorem grid_down (g : Anchored c m d) (h : ∀ i,c.covers m n (v i))
    (w : Trade T B) (i : T) :
    c.covers m (n+1) (d.lower v w i) := by
  rw [lower]
  split
  · exact (h i).sub g.unit.one
  exact (h i).more (Nat.le_succ _)

end Tempo.Auction
