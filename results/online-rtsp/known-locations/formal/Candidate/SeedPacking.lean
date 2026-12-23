import Candidate.BallCredit
namespace OnlineRTSP.Geo
open Network
variable {V : Type} (d : Space V)

def apart (a b : Ball V) := decide (2*(a.2+b.2)<d.d a.1 b.1)

theorem apart_iff (a b : Ball V) : apart d a b=true ↔ 2*(a.2+b.2)<d.d a.1 b.1 := by
  simp [apart]

def heaviest (a : Ball V) (l : List (Ball V)) := cheapest (fun c => -c.2) a l

def chooseBall : List (Ball V) → Option (Ball V × List (Ball V))
  | [] => none
  | a::l =>
    let b := heaviest a l
    some (b,(a::l).filter (apart d b))

def choose (l : List (Ball V)) (k : Nat) :=
  (Bit.listing (chooseBall d) k l).2

def picked (l : List (Ball V)) := choose d l l.length
def spread (S : List (Ball V)) := S.Pairwise (fun a b => apart d a b=true)
def blocks (a b : Ball V) := b.2 ≤ a.2 ∧ d.d a.1 b.1 ≤ 2*(a.2+b.2)

omit d in
theorem heaviest_mem (a : Ball V) (l : List (Ball V)) : heaviest a l ∈ a::l := cheapest_mem ..

omit d in
theorem heaviest_le (a : Ball V) (l : List (Ball V)) {u} (h : u ∈ a::l) :
    u.2 ≤ (heaviest a l).2 := by
  have p := cheapest_le (fun c : Ball V => -c.2) a l h
  unfold heaviest;grind

theorem greedy_pack (l : List (Ball V)) (pos : ∀ b ∈ l, 0 < b.2) (k : Nat) (h : l.length ≤ k) :
    choose d l k ⊆ l ∧ spread d (choose d l k) ∧ ∀ b ∈ l, ∃ a ∈ choose d l k, blocks d a b := by
  induction k generalizing l with
  | zero =>
    have e : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst l;simp [choose,Bit.listing,spread]
  | succ k ih =>
    cases l with
    | nil => simp [choose,Bit.listing,spread,chooseBall]
    | cons a l =>
      let b := heaviest a l
      let v := (a::l).filter (apart d b)
      have m : b ∈ a::l := heaviest_mem ..
      have short : v.length < (a::l).length := by
        have sub : v.Sublist (a::l) := List.filter_sublist
        have e := sub.length_le
        by_cases eq : v.length=(a::l).length
        · have same := sub.eq_of_length eq
          have p : b ∈ v := same.symm ▸ m
          have hot := (apart_iff d b b).mp (List.mem_filter.mp p).2
          rw [d.diag] at hot;have := pos _ m;grind
        · omega
      have pp : ∀ b ∈ v, 0<b.2 := fun _ m => pos _ (List.mem_filter.mp m).1
      obtain ⟨sub,pw,each⟩ := ih v pp (by omega)
      change b::choose d v k ⊆ _ ∧ spread d (b::choose d v k) ∧ ∀ u ∈ a::l,
        ∃ x ∈ b::choose d v k, blocks d x u
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun _ e => (List.mem_filter.mp (sub e)).2,pw⟩,?_⟩
      · intro t e
        rcases List.mem_cons.mp e with rfl|z
        · exact m
        · exact (List.mem_filter.mp (sub z)).1
      · intro u e
        by_cases t : apart d b u=true
        · have inV : u ∈ v := List.mem_filter.mpr ⟨e,t⟩
          obtain ⟨x,m,w⟩ := each u inV
          exact ⟨x,.tail _ m,w⟩
        · have bound := mt (apart_iff d b u).mpr t
          exact ⟨b,.head _,heaviest_le _ _ e,Rat.not_lt.mp bound⟩

theorem step_charge {balls : List (Ball V)} (sep : spread d balls) (e : Edge V) :
    sumOn balls (fun b => credit d b e) ≤ fare d e := by
  induction balls with
  | nil => exact d.pos ..
  | cons a l ih =>
    obtain ⟨first,q⟩ := List.pairwise_cons.mp sep
    change credit d a e+sumOn l _ ≤ _
    by_cases k : credit d a e=0
    · rw [k,Rat.zero_add];exact ih q
    · have one := credit_range d a e
      have free : ∀ b ∈ l, credit d b e=0 := by
        intro b m
        have two := credit_range d b e
        have p := (apart_iff d a b).mp (first _ m)
        have t := d.tri a.1 e.1 b.1
        have := d.symm b.1 e.1
        unfold credit at one two k ⊢
        grind
      rw [sumOn_congr l free,all_zero,Rat.add_zero]
      exact one.2

theorem all_charges {balls : List (Ball V)} (sep : spread d balls) (x : V) (l : List V) :
    sumOn balls (fun s => sumOn (moves x l) (credit d s)) ≤ length d x l := by
  rw [commute]
  exact sumOn_mono _ (fun e _ => step_charge d sep e)

end OnlineRTSP.Geo
