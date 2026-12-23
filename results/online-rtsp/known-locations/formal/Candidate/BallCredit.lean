import Candidate.QuoteMachine
namespace OnlineRTSP.Geo
open Network

abbrev Ball (V : Type) := V × Rat
variable {V : Type} (d : Space V) (s : Ball V)

def inside (u : V) := decide (d.d s.1 u ≤ s.2)
def region (pool : List V) := pool.filter (inside d s)

theorem in_region {pool : List V} {u : V} :
    u ∈ region d s pool ↔ u ∈ pool ∧ d.d s.1 u ≤ s.2 := by simp [region,inside]

def credit (e : Edge V) := min (fare d e) (max 0 (2*s.2-d.d s.1 e.1))

theorem credit_range (e : Edge V) : 0 ≤ credit d s e ∧ credit d s e ≤ fare d e := by
  have q : 0 ≤ fare d e := d.pos ..
  unfold credit;grind

def carry (z x : V) := min s.2 (d.d z x)
theorem carry_step (z x y : V) (hit : d.d s.1 z ≤ s.2) :
    carry d s z y ≤ carry d s z x+credit d s (x,y) := by
  have h := d.tri z x y
  have u := d.tri s.1 z x
  have p := (credit_range d s (x,y)).1
  simp only [carry,credit,fare] at p ⊢
  grind

theorem inside_length (z y : V) (a : d.d s.1 z ≤ s.2) (b : d.d s.1 y ≤ s.2) :
    d.d z y ≤ 2*carry d s z y := by
  have := d.tri z s.1 y;have := d.symm z s.1;have := d.pos z y
  unfold carry;grind

theorem to_next (z x : V) (l : List V) (hit : d.d s.1 z ≤ s.2) :
    length d z (l.filter (inside d s)) ≤
      2*(carry d s z x+sumOn (moves x l) (credit d s)) := by
  induction l generalizing z x with
  | nil =>
    have := d.pos s.1 z;have := d.pos z x
    simp only [List.filter_nil,empty_length,moves,sumOn,List.foldr_nil,carry]
    grind
  | cons a l ih =>
    change _ ≤ 2*(carry d s z x+(credit d s (x,a)+sumOn (moves a l) (credit d s)))
    have b := carry_step d s z x a hit
    rw [List.filter_cons]
    split
    · rename_i insideA
      have p := of_decide_eq_true insideA
      have t := inside_length d s z a hit p
      have r := ih a a p
      rw [next_length]
      have m : carry d s a a = 0 := by
        have := d.pos s.1 a;rw [carry,d.diag];grind
      rw [m] at r;grind
    · have := ih z a hit;grind

variable [DecidableEq V]
def treeCost (d : Space V) (l : List V) (x : V) :=
  sumOn (spanning l x (fare d)) (fare d)

theorem tree_open {l : List V} {r x : V} {t : List V}
    (nd : l.Nodup) (root : r ∈ l) (full : l ⊆ x::t) (part : x::t ⊆ l) :
    treeCost d l r ≤ length d x t := by
  have localPath := moves_local (part (.head _)) (fun _ h => part (.tail _ h))
  apply tree_minimal (.head _) (by simpa) nd localPath
  · intro c h e i m
    have p := (unchanged c e).2
    exact (p i (full m)).trans ((p r (full root)).symm.trans (h r (.head _)))
  · exact fun _ _ => d.pos ..

theorem region_cost (pool : List V) (h : pool.Nodup) (x : V) (l : List V)
    (root : s.1 ∈ pool) (nonneg : 0 ≤ s.2) (all : pool ⊆ x::l)
    (sub : x::l ⊆ pool) :
    treeCost d (region d s pool) s.1 ≤ 2*sumOn (moves x l) (credit d s) := by
  have inB : s.1 ∈ region d s pool := (in_region d s).mpr ⟨root,by rw [d.diag];exact nonneg⟩
  let G := region d s pool
  have full : G ⊆ (x::l).filter (inside d s) := by
    intro u m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨all a,b⟩
  have part : (x::l).filter (inside d s) ⊆ G := by
    intro u m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨sub a,b⟩
  clear all sub
  induction l generalizing x with
  | nil =>
    rw [List.filter_cons,List.filter_nil] at full part
    split at full
    · rename_i ht;rw [ite_eq_left ht] at part
      have z := tree_open d (h.filter _) inB full part
      rw [empty_length] at z;simpa [region,moves,sumOn,Rat.mul_zero] using z
    · exact False.elim (List.not_mem_nil (full inB))
  | cons a l ih =>
    rw [List.filter_cons] at full part
    split at full
    · rename_i ht;rw [ite_eq_left ht] at part
      have z := tree_open d (h.filter _) inB full part
      have u := to_next d s x x (a::l) (of_decide_eq_true ht)
      have e : carry d s x x=0 := by rw [carry,d.diag];grind
      rw [e,Rat.zero_add] at u;exact Rat.le_trans z u
    · rename_i ht;rw [ite_eq_right ht] at part
      have f := ih a full part
      have z := (credit_range d s (x,a)).1
      change _ ≤ 2*(credit d s (x,a)+sumOn (moves a l) (credit d s))
      grind

end OnlineRTSP.Geo
