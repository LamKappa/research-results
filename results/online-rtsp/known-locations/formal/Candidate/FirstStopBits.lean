import Candidate.BoostedEntry
import Candidate.MainGate
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network HeadRule
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}
variable {leg : ∀ i, Leg (V i)} {frame0 : ∀ i, Listing.Record (V i)}
variable {gain : I → Rat} {episode : ∀ i, Refill.Episode (V i)}

def splitLight {V : Type} (l : List (Leg V)) := (l.takeWhile light,l.dropWhile light)

theorem split_light_push {V : Type} (l : List (Leg V)) (v : Leg V) :
    splitLight (l++[v]) =
      if (splitLight l).2.isEmpty && light v then
        ((splitLight l).1++[v],[]) else ((splitLight l).1,(splitLight l).2++[v]) := by
  induction l with
  | nil =>
    by_cases a : light v=true
    · simp [splitLight,a]
    · simp [splitLight,a]
  | cons y l ih =>
    by_cases h : light y=true
    · have z : ∀ l : List (Leg V), splitLight (y::l)=(y::(splitLight l).1,(splitLight l).2) := by
        intro l;simp [splitLight,h]
      rw [List.cons_append,z,z,ih]
      by_cases e : ((splitLight l).2.isEmpty && light v)=true <;> simp [e]
    · simp [splitLight,h]

omit dv fv in
theorem Calc.splitLight {l : ∀ i, List (Leg (V i))} (h : Calc N s l) :
    Calc N s (fun i => Bit.splitLight (l i)) := by
  apply h.scan (fun _ => Bit.splitLight) (PT.const h.input (.node .tip .tip))
  · have limit := h.bound.plus (Bounded.const N 2)
    apply (limit.reindex Visit.i).le
    intro j
    have v := width_append (j.prev.takeWhile light) (j.prev.dropWhile light)
    rw [List.takeWhile_append_dropWhile] at v
    have b := width_append j.prev (j.a::j.rest)
    have := width_length (j.a::j.rest)
    rw [←j.eq] at b
    rw [Bit.splitLight,width_pair];omega
  · intro z e t ctx
    have l : Ready (fun j => N j.i) z (fun j => light j.a) := by
      apply (((ctx.const 0).ratLt e.snd.snd.snd.fst.use).not).same
      intro j;apply Bool.eq_iff_iff.mpr;simp [light]
    have v := t.fst.append e.singleton
    have w := t.snd.append e.singleton
    have blank : Calc (fun j => N j.i) z (fun j => ([]:List (Leg (V j.i)))) :=
      PT.const ctx.input .tip
    exact (Calc.ifThen (t.snd.empty.and l) (v.pair blank) (t.fst.pair w)).same
      (fun j => (split_light_push j.prev j.a).symm)

end OnlineRTSP.Bit

