import RP.SF167.Prices

/-! If a true factor has at most two unfinished projected vertices just
before its assigned time, every later nonzero projection of a public word
onto the factor is the same. Orders at ties are immaterial for this statement. -/
namespace R67
open Finset
noncomputable section
open scoped Classical

namespace History
variable {E : Type} [DecidableEq E]

/-- All events strictly before t. For t itself use the preceding blocks. -/
def before : History E → Finset E → ℚ → ℚ → Finset E
  | .done,P,_,_ => P
  | .tick e α h,P,s,t => if s+α < t then before h (insert e P) (s+α) t else P

def endTime : History E → ℚ
  | .done => 0
  | .tick _ α h => α + endTime h

def bought : History E → Finset E → Finset E
  | .done,P => P
  | .tick e _ h,P => bought h (insert e P)

end History

namespace Net
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A : Finset R} {h : History E} {w : E → ℚ}

theorem before_closed (hh : g.Progress P w h) (now t : ℚ)
    {z : Stamp V} (hz : z ∈ g.records h P now) (ht : t ≤ z.start) :
    g.closed (h.before P now t) z.cut := by
  induction hh generalizing now with
  | done => simp [records] at hz
  | @tick P w e d tail _ _ hd _ _ _ ih =>
    rw [History.before]
    split
    next he =>
      rw [records,List.mem_append] at hz
      rcases hz with hb|hb
      · unfold batch at hb
        split at hb
        · obtain ⟨S,_,eq⟩ := List.mem_map.mp hb
          have hc : z.start = now := (congrArg Stamp.start eq).symm
          linarith
        · contradiction
      · exact ih _ hb
    next => exact (g.record_active (.tick (P:=P) (w:=w) (e:=e) (t:=d)
      (h:=tail) (by assumption) (by assumption) hd (by assumption) (by assumption)
      (by assumption)) now z hz).1

theorem growth_end (hh : g.Progress P w h) : g.serves (h.bought P) := by
  induction hh with
  | done hf => exact hf
  | tick _ _ _ _ _ _ ih => exact ih

theorem growth_after (hh : g.Progress P w h) (now t : ℚ) (ht : now+h.endTime < t) :
    h.before P now t = h.bought P := by
  have nn {P' h' w'} (hh' : g.Progress P' w' h') : 0 ≤ h'.endTime := by
    induction hh' with
    | done => exact le_rfl
    | tick _ _ hd _ _ _ ih => exact add_nonneg hd ih
  induction hh generalizing now with
  | done => rfl
  | @tick P w e d tail _ _ hd _ _ htail ih =>
    rw [History.endTime] at ht
    have hlo : now+d < t := by linarith only [ht,nn htail]
    rw [History.before,ite_eq_left hlo,History.bought,ih (now+d) (by linarith)]

def leadWord (g : Net V E D) (P F B : Finset E) (C : Finset V) (d : D) : Bit :=
  if g.target P F d = C ∧ ¬g.walk B (g.ask d).1 (g.ask d).2 then 1 else 0

/-- There are at most two old locations for unfinished demands of C.
The alternative allows C to have no unfinished demand at all. -/
def twin (g : Net V E D) (P F B : Finset E) (C : Finset V) : Prop :=
  ∀ d d', g.leadWord P F B C d ≠ 0 → g.leadWord P F B C d' ≠ 0 →
   (g.walk B (g.ask d).1 (g.ask d').1 ∧ g.walk B (g.ask d).2 (g.ask d').2) ∨
   (g.walk B (g.ask d).1 (g.ask d').2 ∧ g.walk B (g.ask d).2 (g.ask d').1)

theorem twin_finished {B : Finset E} (hb : g.serves B) (P F : Finset E) (C : Finset V) :
    g.twin P F B C := by
  intro d _ hn
  simp [leadWord,hb d] at hn

theorem twin_project {B : Finset E} {C : Finset V} {l : V → Bit}
    (h0 : g.twin P F B C) (hc : g.closed B l)
    (hn : g.isolate P F C (g.sig l) ≠ 0) :
    g.isolate P F C (g.sig l) = g.leadWord P F B C := by
  have formula (d : D) : g.isolate P F C (g.sig l) d =
      if g.target P F d = C then l (g.ask d).1 - l (g.ask d).2 else 0 := rfl
  have live (d : D) (hd : g.isolate P F C (g.sig l) d ≠ 0) :
      g.leadWord P F B C d ≠ 0 ∧ l (g.ask d).1 ≠ l (g.ask d).2 := by
    rw [formula] at hd
    split at hd
    next h =>
      have hneq : l (g.ask d).1 ≠ l (g.ask d).2 := mt sub_eq_zero.mpr hd
      have hw : ¬g.walk B (g.ask d).1 (g.ask d).2 := fun hw => hneq (g.walk_const hw hc)
      exact ⟨by simp [leadWord,h,hw],hneq⟩
    next => contradiction
  obtain ⟨j,hj⟩ : ∃ d, g.isolate P F C (g.sig l) d ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨h1,h2⟩ := live j hj
  funext d
  by_cases h3 : g.leadWord P F B C d = 0
  · by_cases h4 : g.isolate P F C (g.sig l) d = 0
    · exact h4.trans h3.symm
    exact ((live d h4).1 h3).elim
  have hsep : l (g.ask d).1 ≠ l (g.ask d).2 := by
    rcases h0 j d h1 h3 with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [← g.walk_const e1 hc,← g.walk_const e2 hc]
      exact h2
    · rw [← g.walk_const e1 hc,← g.walk_const e2 hc]
      exact h2.symm
  have hg : g.target P F d = C := by
    by_contra hh
    exact h3 (by simp [leadWord,hh])
  rw [formula,ite_eq_left hg,(bit_cases _).resolve_left (sub_ne_zero.mpr hsep),
    (bit_cases _).resolve_left h3]

theorem fixed_from_twins (h0 : g.Progress P w h) (F : Finset E) (τ : Finset V → ℚ)
    (ht : ∀ c, g.twin P F (h.before P 0 (τ c)) c) :
    let arr := g.records h P 0
    g.fixedTail P F arr.get univ τ (fun c => g.leadWord P F (h.before P 0 (τ c)) c) := by
  intro arr i _ c hc hn
  exact twin_project (ht c) (before_closed h0 0 _ (arr.get_mem i) hc) hn

end Net
end
end R67
