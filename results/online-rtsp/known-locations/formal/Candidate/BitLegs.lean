import Candidate.BitRestore
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

def flatLeg (a : Record (Site k)) := (a.atTime,tagSite a.item)

def endOf (x : Site k) : Log k → Site k
  | [] => x
  | ⟨_,.job _⟩::w => endOf x w
  | ⟨_,.go y⟩::w => endOf y w

def flySite (x : Site k) : Act k → Site k
  | .job _ => x
  | .go y => y

theorem add_end (x : Site k) (l : Log k) (e : Record (Act k)) :
    endOf x (l++[e])=flySite (endOf x l) e.item := by
  induction l generalizing x with
  | nil => rcases e with ⟨t,a⟩;cases a <;> rfl
  | cons a l ih =>
    rcases a with ⟨_,v⟩;cases v <;> rw [List.cons_append,endOf,endOf] <;> apply ih

theorem add_leg (x : Site k) (l : Log k) (e : Record (Act k)) :
    legs x (l++[e])=legs x l++legs (endOf x l) [e] := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨b,y⟩
    cases y with
    | job i => exact ih _
    | go z => rw [List.cons_append,legs,legs,endOf];split <;> simp [ih]

def flightLog (l : Log k) := (tagSite (endOf none l),(legs none l).map flatLeg)

theorem flight_width (l : Log k) (b : Nat) (h : Short b l) :
    width (flightLog l) ≤ 4*k+5+((8*b+4*k+14)*b+1)+1 := by
  have u : ∀ p ∈ (legs none l).map flatLeg, width p ≤ 8*b+4*k+13 := by
    intro p e
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp e
    have := legs_stamp none l h.stamps a m
    have := width_location a.item
    have := (rwidth a.atTime).2
    rw [flatLeg,width_pair];omega
  have e := width_list u
  rw [List.length_map] at e
  rw [flightLog,width_pair]
  exact Nat.add_le_add (Nat.add_le_add (width_location _) (Nat.le_trans e
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (legs_length ..) h.count))
      (Nat.le_refl _)))) (Nat.le_refl _)

variable {I : Type} {n m : I → Nat} {s : I → Expr} {w : ∀ i, Log (m i)}

theorem Script.legList (h : Script n s w) (dim : Bounded n m) :
    Display n s (fun i => legs none (w i)) (fun _ => flatLeg) := by
  let F := fun i (l : Log (m i)) => flightLog l
  have size : Bounded (fun j : Visit w => n j.i) (fun j => width (j.prefixValue F)) := by
    have a := (Bounded.const n 4).times dim
    have b := h.values.bound
    have c := ((((Bounded.const n 8).times b).plus a).plus (Bounded.const _ 14)).times b
    have g := ((a.plus (Bounded.const _ 5)).plus (c.plus (Bounded.const _ 1))).plus (Bounded.const _ 1)
    apply (g.reindex Visit.i).le
    intro j
    have t := size_short (w j.i)
    rw [j.eq] at t
    have z := flight_width _ _ t.of_head
    rw [←j.eq] at z
    exact z
  have out : Ready n s (fun i => F i (w i)) := by
    refine h.list.scan F (h.values.const ((0:Nat),([] : List (Rat × Nat)))) size ?_
    intro z a old ctx
    have act : Ready _ z (fun j => flatAction j.a) := a
    have x : Ready _ z (fun j => tagSite (endOf none j.prev)) := old.fst
    apply act.action (fun j v => F j.i (j.prev++[v]))
    · intro J z' p y q u b
      have eg := (x.pull p q).siteEq b
      have c := old.snd.pull p q
      have f := u.pair b
      apply (b.pair (eg.ite c (c.append (f.cons (f.nil _))))).same
      intro j
      simp only [F,flightLog,add_end,flySite,add_leg,List.map_append,decide_eq_true_eq,
        Visit.prefixValue]
      rw [legs];split
      · simp [legs]
      · rfl
    · intro J z' p y q u b
      apply (old.pull p q).same
      intro j
      simp only [F,flightLog,Visit.prefixValue,add_end,flySite,add_leg,legs,List.append_nil]
  exact out.snd

end OnlineRTSP.Bit
