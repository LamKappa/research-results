import Candidate.Offline2087.RTriple

namespace Offline2087.Completion
open Price Presents

def top (f : Nat → R) : Nat → R
  | 0 => f 0
  | n+1 => max (top f n) (f (n+1))

theorem top_attained (f : Nat → R) (n : Nat) : ∃ i ≤ n, top f n=f i := by
  induction n with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    rw [top]
    rcases total (top f n) (f (n+1)) with a|a
    · exact ⟨n+1,by omega,max_right a⟩
    · obtain ⟨i,h,t⟩ := ih
      exact ⟨i,by omega,(max_left a).trans t⟩

theorem dominates {a b : R} : a≤max a b ∧ b≤max a b := by
  rcases total a b with q|q
  · rw [max_right q];exact ⟨q,le_refl _⟩
  · rw [max_left q];exact ⟨le_refl _,q⟩

theorem top_ge (f : Nat → R) (m n : Nat) (h : m≤n) : f m ≤ top f n := by
  induction n with
  | zero => rw [show m=0 by omega,top];exact le_refl _
  | succ n ih =>
    rw [top]
    by_cases t : m=n+1
    · rw [t];exact dominates.2
    · exact le_trans (ih (by omega)) dominates.1

def quoted (i : Nat) (X Y : Triple) :=
  top (fun k => top (fun l => band i k l X Y) i) i

theorem exact_max (i : Nat) (X Y : Triple) :
    (∃ k≤i, ∃ l≤i, quoted i X Y=band i k l X Y) ∧
    ∀ k≤i, ∀ l≤i, band i k l X Y ≤ quoted i X Y := by
  let f := fun k => top (fun l => band i k l X Y) i
  obtain ⟨k,u,p⟩ := top_attained f i
  obtain ⟨l,v,q⟩ := top_attained (fun l => band i k l X Y) i
  exact ⟨⟨k,u,l,v,p.trans q⟩,fun s a t b =>
    le_trans (top_ge (fun l => band i s l X Y) t i b) (top_ge f s i a)⟩

def masked (i : Nat) (b : R) :=
  if i=0 then max (embed Tail.low*b) (embed Tail.high*b) else embed Tail.high*b

theorem signed (b : R) : (b≤embed 0 → masked 0 b=embed Tail.low*b) ∧
    (embed 0≤b → masked 0 b=embed Tail.high*b) :=
  sign_discount ((reflects Tail.low Tail.high).mpr (by decide +kernel))

/-- (7), second line, for all real ordered triples. The strict branch
choice at zero causes no ambiguity. -/
theorem second_line (X Y : Triple) (h : ascending X) (g : ascending Y)
    (i : Nat) (hi : i≤3) :
    masked i (quoted i X Y) ≤
      embed (Tail.rentAt i)+(D i X+D i Y)*embed (1/2)+embed Tail.cov := by
  obtain ⟨k,hk,l,hl,att⟩ := (exact_max i X Y).1
  obtain ⟨U,u,a⟩ := realize h
  obtain ⟨V,v,b⟩ := realize g
  have lbound (m : Nat) : embed (discount i m)*band i k l X Y≤
      embed (Tail.rentAt i)+(D i X+D i Y)*embed (1/2)+embed Tail.cov :=
    ((fixed _).mul (a.table b i k l)).le
      (((fixed _).add ((a.prices i).add (b.prices i)).half).add (fixed _))
      (fun n => price_bound_all (U n) (V n) (u n) (v n) hi hk hl m)
  rw [att,masked]
  have dh : discount i 1 = Tail.high := by
    unfold discount priceFactor
    rw [ite_eq_right (by omega)]
    decide +kernel
  have s := lbound 1
  rw [dh] at s
  split
  · next e =>
      have dl : discount i 0=Tail.low := by rw [e];decide +kernel
      have r := lbound 0
      rw [dl] at r
      exact max_bound r s
  · exact s

end Offline2087.Completion
