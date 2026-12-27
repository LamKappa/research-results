import Candidate.Offline2087.Capture

/-! Decomposing H ∖ A into rooted circuits. No contraction across
different physical anchors is ever used as a zero-cost move. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} {H : List V} {g : Graph V} {x : V}

theorem all_moves (x : V) (w : List V) : x::w ⊆ endpoint x w :: sources (moves x w) := by
  induction w generalizing x with
  | nil => exact fun _ m => m
  | cons v w ih =>
    intro z m
    change z ∈ endpoint v w :: x :: sources (moves v w)
    rcases List.mem_cons.mp m with t|t
    · rw [t];exact .tail _ (.head _)
    · have := ih v t
      simp only [List.mem_cons] at *;grind

variable [DecidableEq V]

theorem after_one {w : Trip V} (p : Packed (x::H) g) (t : Recorded x x g w) :
    Packed H w.left := by
  refine ⟨t.parity,?_⟩
  intro S s c
  let T := fun v => if v ∈ x::w.way then true else S v
  have seen (v) (h : v ∈ x::w.way) : T v=true := ite_eq_left h
  have root (v) (m : v ∈ x::H) : T v=true := by
    rcases List.mem_cons.mp m with rfl|k
    · exact seen _ (.head _)
    · unfold T;rw [s v k];split <;> rfl
  have left (e) (m : e ∈ w.left) : T e.1=S e.1 ∧ T e.2=S e.2 := by
    have a : e.1 ∉ x::w.way := fun u => t.spent _ u _ m (.inl rfl)
    have b : e.2 ∉ x::w.way := fun u => t.spent _ u _ m (.inr rfl)
    exact ⟨ite_eq_right a,ite_eq_right b⟩
  have ok : ConstantOn T g := by
    intro e m
    rcases t.support e m with h|⟨a,b⟩
    · rw [(left e h).1,(left e h).2,c e h]
    · rw [seen e.1 a,seen e.2 b]
  intro e v
  have e₀ := p.attached T root ok e (t.sub v)
  rwa [(left e v).1,(left e v).2] at e₀

def collect : List V → Graph V → List (Graph V)
  | [],_ => []
  | x::xs,g =>
    let z := trace g.length x g
    moves x z.way :: collect xs z.left

structure Split (H : List V) (g : Graph V) (bs : List (Graph V)) : Prop where
  legs : Chapters H bs
  bill : ∀ w, symm w → sumOn bs.flatten w = sumOn g w
  size : bs.flatten.length=g.length
  seen : ∀ v ∈ vertices g, v ∈ H ∨ v ∈ sources bs.flatten

theorem collect_spec (p : Packed H g) : Split H g (collect H g) := by
  induction H generalizing g with
  | nil =>
    have e : g=[] := by
      cases a : g with
      | nil => rfl
      | cons h l =>
        have k := p.attached (fun _ => false) (by simp) (fun _ _ => rfl)
          h (by rw [a];exact .head _)
        contradiction
    subst g
    refine ⟨?_,fun _ _ => rfl,rfl,?_⟩
    · intro _ m;contradiction
    · intro v m;simp [vertices,sources] at m
  | cons a l ih =>
    let z := trace g.length a g
    have t : Recorded a a g z := runs_trace (even_loop _ p.even) (Nat.le_refl _)
    have tail := ih (after_one p t)
    have m : Excursion (a::l) (moves a z.way) := by
      refine ⟨a,.head _,?_⟩
      have u := trail_moves a z.way
      rwa [t.finish] at u
    change Split (a::l) g (moves a z.way::collect l z.left)
    constructor
    · intro w h
      rcases List.mem_cons.mp h with rfl|q
      · exact m
      · obtain ⟨v,k,b⟩ := (tail.legs w q).rooted
        exact ⟨v,.tail _ k,b⟩
    · intro w s
      rw [List.flatten_cons,sum_append,tail.bill w s,t.payment w s]
    · rw [List.flatten_cons,List.length_append,moves_length,tail.size,t.size]
    · intro v h
      obtain ⟨e,k,d⟩ := (vertex_iff ..).mp h
      simp only [List.flatten_cons,sources,List.map_append,List.mem_append,List.mem_cons]
      rcases t.support e k with q|q
      · have b := tail.seen v ((vertex_iff ..).mpr ⟨e,q,d⟩)
        unfold sources at b;grind
      · have hit : v ∈ a::z.way := by grind
        have seen := all_moves a z.way hit
        rw [t.finish,sources] at seen
        grind

end Offline2087.Quota
