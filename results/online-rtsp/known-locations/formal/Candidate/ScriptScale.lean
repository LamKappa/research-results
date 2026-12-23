import Candidate.UnitInstances
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


open Drive
variable {π σ : V→Rat} {path : Script V}

def stamp (k : Rat) (a : Tick V) : Tick V := (k*a.1,a.2)
def stretch (k : Rat) (p : Script V) := p.map (stamp k)

omit [DecidableEq V] in
theorem Factor.run (f : Factor k d d') (h : Runs d π x u path y v) :
    Runs d' (changeClock k π) x (k*u) (stretch k path) y (k*v) := by
  induction path generalizing x u with
  | nil => exact ⟨h.1,(cancel_pos f.positive).mpr h.2⟩
  | cons a path ih =>
    obtain ⟨b,z,c⟩ := a
    obtain ⟨pre,act,rest⟩ := h
    refine ⟨(cancel_pos f.positive).mpr pre,
      fun e => ⟨(act e).1,(cancel_pos f.positive).mpr (act e).2⟩,?_⟩
    have t := ih rest
    cases c
    · change Runs _ _ z (k*b+d'.d x z) _ _ _
      rw [f.edge,←Rat.mul_add];exact t
    · exact t

omit [DecidableEq V] in
theorem same_customers (k : Rat) (path : Script V) :
    done (stretch k path)=done path := by
  induction path with
  | nil => rfl
  | cons a path ih =>
    obtain ⟨b,z,c⟩ := a
    cases c
    · exact ih
    · exact congrArg (List.cons z) ih

omit [DecidableEq V] in
theorem scaled_past (p : 0<k) (u : Rat) (path : Script V) :
    throughTime (k*u) (stretch k path)=stretch k (throughTime u path) := by
  induction path with
  | nil => rfl
  | cons a path ih =>
    unfold throughTime stretch at *
    by_cases e : a.1≤u
    · simp only [List.map_cons,List.takeWhile,stamp,(cancel_pos p).mpr e,e,decide_true];exact congrArg _ ih
    · simp only [List.map_cons,List.takeWhile,stamp,mt (cancel_pos p).mp e,e,decide_false,List.map_nil]

theorem unscale {a : Rat} (e : w*k=1) : w*(k*a)=a := by
  rw [←Rat.mul_assoc,e,Rat.one_mul]

omit [DecidableEq V] in
theorem reports (_p : 0<k) (q : 0<w) (e : w*k=1) (h : See π σ u) :
    See (changeClock k π) (changeClock k σ) (k*u) := by
  intro x v le
  have a := (cancel_pos q).mpr le
  rw [unscale e] at a
  unfold changeClock
  rw [←cancel_pos q,←cancel_pos (u:=k*σ x) (v:=v) q,unscale e,unscale e]
  exact h x _ a

def restore (k w : Rat) (f : (V→Rat) → Script V) (π : V→Rat) :=
  stretch w (f (changeClock k π))

omit [DecidableEq V] in
theorem know {f : (V→Rat) → Script V} (p : 0<k) (q : 0<w) (e : w*k=1) (h : Online f) :
    Online (restore k w f) := by
  intro r r' now hs
  have obs := h _ _ _ (reports p q e hs)
  have z := congrArg (stretch w) obs
  rw [←scaled_past q,←scaled_past q,unscale e] at z
  exact z

end OnlineRTSP.Dilation

