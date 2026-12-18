import RP.Tempo.Image
namespace Tempo
open QCode Finset
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : Scale}
    {x : I → Word} {a : I → ℚ} {p : ∀ i,A i → ℚ}
    {l : ∀ i,List (A i)} {q : ∀ i,List (A i × ℚ)}
    {M : ∀ i,Finset (A i)} {v : ∀ i,A i}

theorem round_width (a : ℚ) : breadth (a.floor:ℚ) ≤ breadth a+2 := by
  have ht : |(a.floor:ℚ)| ≤ (2:ℚ)^(breadth a+1) := by
    have hb := abs_le.mp (Chart.number a)
    have hl := Rat.lt_floor_add_one a
    rw [Int.cast_add,Int.cast_one] at hl
    have hu : (1:ℚ)≤2^breadth a := one_le_pow₀ (by norm_num)
    rw [pow_succ,abs_le]
    constructor <;> linarith [Rat.floor_le a]
  apply le_trans (b:=1+(breadth a+1)) _ (by omega)
  apply width_le
  · rw [Rat.num_intCast]
    have hh : ((a.floor.natAbs:ℕ):ℚ) ≤ 2^(breadth a+1) := by
      rw [Nat.cast_natAbs,Int.cast_abs];exact ht
    exact_mod_cast hh
  rw [Rat.den_intCast]
  exact Nat.one_le_pow _ _ (by decide)

theorem rounded (m : Scale) (a : ℚ) : room m (a.floor:ℚ) ≤ 8+2*room m a := by
  have hs := space_upper m (a.floor:ℚ)
  have ht := space_lower m a
  cases m
  · simp only [digits] at *;omega
  simp only [digits] at *
  have := round_width a
  omega

theorem Ready.floor (ha : Ready m x a) :
    Ready m x (fun i => ((a i).floor:ℚ)) := by
  apply ha.use.thenDo
  exact Fast.atom .floor (fun _ => rfl)
    (((Small.const _ 8).add ((Small.const _ 2).mul (Small.refl _))).mono (fun _ => rounded m _))

theorem Ready.trim (ha : Ready m x a) :
    Ready m x (fun i => Rates.trim (a i)) :=
  (Ready.fixed m x (0:ℚ)).ratMax
    ((ha.div (Ready.fixed _ _ Rates.ε)).floor.mul (Ready.fixed _ _ Rates.ε))

theorem Ready.priceList (hl : Ready m x l) (hs : CanCall m x p) :
    Ready m x (fun i => Rates.Desk.pack (l i) (p i)) :=
  hl.map _ fun r a ha _ => ha.zip (hs r a ha)

variable [∀ i,DecidableEq (A i)]
theorem get_price {α : Type} [DecidableEq α] (l : List (α × ℚ)) (i : α) :
    Rates.Desk.read l i=Tickets.read (fun _ => 0) l i := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨j,b⟩ := a
    rw [Rates.Desk.read,Tickets.read,ih]

theorem Ready.readPrices (hq : Ready m x q) :
    CanCall m x (fun i => Rates.Desk.read (q i)) := by
  intro J j y r a ha
  have ht := CanCall.fixed m y (fun i => A (j i)) (0:ℚ)
  exact (ht.read_one (hq.via r) ha).change fun _ => (get_price ..).symm

theorem Ready.only (hm : Ready m x M) (hs : CanCall m x p) :
    CanCall m x (fun i (a : A i) => if a ∈ M i then p i a else 0) :=
  fun ⦃_ _ _⦄ r a ha => (ha.setMem (hm.via r)).ite (hs r a ha) (Ready.fixed ..)

end Tempo
