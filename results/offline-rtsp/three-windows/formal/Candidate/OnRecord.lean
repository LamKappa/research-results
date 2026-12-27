import Candidate.FrameWidth
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

theorem travel_even (v : Site k) : decide (tagAct (.go v)%2=1) = false :=
  decide_eq_false (by rw [tagAct];omega)
theorem job_odd (i : Fin k) : decide (tagAct (.job i)%2=1) = true :=
  decide_eq_true (by rw [tagAct];omega)

def whichGo (act : Act k) (_e : decide (tagAct act%2=1)=false) : Site k :=
  match act with
  | .go x => x
  | .job _ => none

theorem go_proof (act : Act k) (e : decide (tagAct act%2=1)=false) :
    act=.go (whichGo act e) := by
  cases act with
  | go => rfl
  | job x => rw [job_odd] at e;contradiction

def whichJob (act : Act k) (e : decide (tagAct act%2=1)=true) : Fin k :=
  match act with
  | .go x => False.elim (by rw [travel_even] at e;contradiction)
  | .job i => i

theorem job_proof (act : Act k) (e : decide (tagAct act%2=1)=true) :
    act=.job (whichJob act e) := by
  cases act with
  | go x => rw [travel_even] at e;contradiction
  | job => rfl

variable {I X : Type} [Codec X] {n m : I → Nat} {s : I → Expr}
    {v : ∀ i, Record (Act (m i))}

theorem Ready.action (h : Ready n s (fun i => flatAction (v i)))
    (g : ∀ i, Record (Act (m i)) → X)
    (go : ∀ {J : Type} {z : J → Expr} (p : J → I) (y : ∀ j, Site (m (p j))),
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Ready (fun j => n (p j)) z (fun j => (v (p j)).atTime) →
      Ready (fun j => n (p j)) z (fun j => tagSite (y j)) →
      Ready (fun j => n (p j)) z (fun j => g (p j) ⟨(v (p j)).atTime,.go (y j)⟩))
    (job : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, Fin (m (p j))),
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Ready (fun j => n (p j)) z (fun j => (v (p j)).atTime) →
      Ready (fun j => n (p j)) z (fun j => (x j).val) →
      Ready (fun j => n (p j)) z (fun j => g (p j) ⟨(v (p j)).atTime,.job (x j)⟩)) :
    Ready n s (fun i => g i (v i)) := by
  have all : Ready n s s := PT.id h.input
  apply h.snd.parity.choose
  · let D := {i // decide (tagAct (v i).item%2=1)=false}
    let y : ∀ j : D, Site (m j.val) := fun j => whichGo _ j.property
    have eq (j : D) : (v j.val).item=.go (y j) := go_proof _ j.property
    have a := h.reindex (fun j : D => j.val)
    have t : Ready (fun j : D => n j.val) (fun j => s j.val) (fun j => tagSite (y j)) := by
      apply a.snd.half.same
      intro j;change tagAct (v j.val).item/2=_
      rw [eq,tagAct];omega
    apply (go (fun j : D => j.val) y (all.reindex _) a.fst t).same
    intro j
    rw [←eq]
  · let D := {i // decide (tagAct (v i).item%2=1)=true}
    let x : ∀ j : D, Fin (m j.val) := fun j => whichJob _ j.property
    have eq (j : D) : (v j.val).item=.job (x j) := job_proof _ j.property
    have a := h.reindex (fun j : D => j.val)
    have t : Ready (fun j : D => n j.val) (fun j => s j.val) (fun j => (x j).val) := by
      apply a.snd.half.same
      intro j;change tagAct (v j.val).item/2=_
      rw [eq,tagAct];omega
    apply (job (fun j : D => j.val) x (all.reindex _) a.fst t).same
    intro j
    rw [←eq]

end OnlineRTSP.Bit
