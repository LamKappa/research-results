import RP.SF167.TimeDeskGrid
namespace Tempo.Flight
open R67 R67.Net R67.Net.Band R67.Net.Band.Desk Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [Fintype V]
    {g : Net V E D} {P F N : Finset E} {S A L H : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {a b : V} {k n : ℕ}
    {q : V → V → ℚ} {f : Sheet V E} {st : Printed V E} {z : Finset V × Finset V}
    {l : List (Finset V × Finset V)}
noncomputable section
open scoped Classical

variable {r : ℕ}

def Sized (d : Chart) (m : Scale) (t : Printed V E) :=
  (∀ a b,d.accepts m (t.toll a b)) ∧ t.quotes.card ≤ capCount V

omit [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] in
theorem Sized.relax (h : Sized (d.grow n) m st) (e : n≤r) :
    Sized (d.grow r) m st :=
  ⟨fun x y => (h.1 x y).weaken e,h.2⟩

theorem check_fits (g : Net V E D) (N : Finset E) (p : V → ℚ) (f : Sheet V E)
    (h : ∀ x y,d.accepts m (q x y)) : Sized d m (check g N p q f) := by
  dsimp only [check,Sized]
  rw [fetch_buffer (by simp)]
  exact ⟨h,bid_bound ..⟩

theorem draft_ok (g : Net V E D) (N L H) (k : ℕ) (h : RatesOk d m p)
    (hx : Sized (d.grow n) m st) :
    Sized (d.grow (n+draftLimit (2*(3*k)+1) (Fintype.card V))) m
      (brief g N p L H k st) := by
  apply check_fits
  intro x y
  exact ((h.lift n).update hx.1 g N L H _ x y).exportTo le_rfl

theorem close_ok (g : Net V E D) (N L) (h : RatesOk d m p)
    (hx : Sized (d.grow n) m st) :
    Sized (d.grow (n+1+Fintype.card V)) m (Desk.extend g N p L st) := by
  apply check_fits
  intro x y
  have ha : ∀ x y,(d.grow (n+1)).accepts m (arcAt st.toll p L x y) := by
    intro u v
    rw [arcAt]
    exact chart_sum (hx.1 u v) ((h.maximum L).raise _)
  exact ((hx.1 x y).weaken (by omega)).mins (route_price g N ha x y).plus

def rent (k v : ℕ) := draftLimit (2*(3*k)+1) v+1+v

theorem stretch (g : Net V E D) (N L H) (k : ℕ) (h : RatesOk d m p)
    (hx : Sized (d.grow n) m st) :
    Sized (d.grow (n+rent k (Fintype.card V))) m (Desk.push g N p L H k st) := by
  have hu := draft_ok g N L H k h hx
  rw [Desk.push]
  split
  · dsimp only
    split
    · exact (close_ok g N (L ∪ H) h hu).relax (by unfold rent;omega)
    exact hu.relax (by unfold rent;omega)
  exact hx.relax (Nat.le_add_right ..)

theorem end_size (g : Net V E D) (N) (k : ℕ) (h : RatesOk d m p)
    (hi : ∀ x y,d.accepts m ((initial g N p).toll x y)) (l : List (Finset V × Finset V)) :
    Sized (d.grow (l.length * rent k (Fintype.card V))) m
      (l.foldr (printStep g N p k) (initial g N p)) := by
  induction l with
  | nil => exact ⟨fun a b => (hi a b).raise _,bid_bound ..⟩
  | cons z l ih =>
    rw [List.length_cons,Nat.succ_mul,List.foldr_cons]
    exact stretch g _ _ _ k h ih

end
end Tempo.Flight
