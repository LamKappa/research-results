import Candidate.GridDimensions
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

def Sheet.tests (s t : Sheet) (u : Nat) :=
  payable s.size u &&
    (if t.size<s.size then s.cert t (u*rep t.size s.size)
     else decide (s.size<t.size) && t.cert s (repeatDigit 1 t.size*expand s.size t.size u))

theorem price_cover (a : ∀ i∈l,covered (F i)=true) (u : Nat) :
    ∀ i∈prices l u,covered (F i.1)=true := by
  intro i h
  apply a
  rw [←trace_left l u]
  exact List.mem_map_of_mem h

theorem small_first (ok : payable l.length u=true)
    (less : w.length<l.length)
    (pay : (rolls l F).cert (rolls w G) (u*rep w.length l.length)=true)
    (a : ∀ i∈l,covered (F i)=true) (d : ∀ j∈w,covered (G j)=true) :
    ∀ i∈prices l u,∀ j∈w,scalarUpper (up16 (G j) (F i.1))≤priceAt i.2 := by
  have le : w.length<(prices l u).length := by rw [trace_count];exact less
  have c := settle le d (price_cover a u) (fun t => t.1.2)
    (fun _ h => (trace_grid ok).2 _ (occurs.mp h).1)
  have h : grid (table (prices l u) w) (fun t => t.1.2) = u*rep w.length l.length := by
    rw [←lift_first (prices l u) w Prod.snd (by omega),(trace_grid ok).1,trace_count]
  rw [h,price_rolls] at c
  intro i m j n
  rw [swaps];exact c pay i m j n

theorem small_second (ok : payable l.length u=true)
    (less : l.length<w.length)
    (pay : (rolls w G).cert (rolls l F)
      (repeatDigit 1 w.length*expand l.length w.length u)=true)
    (a : ∀ i∈l,covered (F i)=true) (d : ∀ j∈w,covered (G j)=true) :
    ∀ i∈prices l u,∀ j∈w,scalarUpper (up16 (G j) (F i.1))≤priceAt i.2 := by
  have le : (prices l u).length<w.length := by rw [trace_count];exact less
  have c := settle le (price_cover a u) d (fun t => t.2.2)
    (fun _ h => (trace_grid ok).2 _ (occurs.mp h).2)
  have hd : ∀ v∈prices l u,v.2<radix :=
    fun i m => Nat.lt_of_le_of_lt ((trace_grid ok).2 i m) (by decide +kernel)
  have h : grid (table w (prices l u)) (fun t => t.2.2)=
      repeatDigit 1 w.length*expand l.length w.length u := by
    rw [←lift_second w (prices l u) Prod.snd,←expand_correct le hd,
      (trace_grid ok).1,trace_count]
  rw [h,price_rolls] at c
  intro i m j n
  exact c pay j n i m

theorem sheet_prices {x : A} (a : ∀ i∈l,covered (F i)=true) (d : ∀ j∈w,covered (G j)=true)
    (test : (rolls l F).tests (rolls w G) u=true) (m : l[i]?=some x) :
    ∀ j∈w,scalarUpper (up16 (G j) (F x))≤priceAt (read u i) := by
  rw [Sheet.tests,Bool.and_eq_true] at test
  obtain ⟨p,k⟩ := test
  change payable l.length u=true at p
  split at k
  · rename_i low
    have sm : w.length<l.length := low
    have b := small_first (F:=F) (G:=G) (u:=u) p sm k a d
    exact b (x,read u i) (read_visible m u)
  · obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp k
    have sm : l.length<w.length := of_decide_eq_true s
    have b := small_second (F:=F) (G:=G) (u:=u) p sm t a d
    exact b (x,read u i) (read_visible m u)

end OnlineRTSP.Deterministic.Columns

