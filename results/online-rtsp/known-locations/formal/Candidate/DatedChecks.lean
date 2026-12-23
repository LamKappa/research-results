import Candidate.ReceiptChain
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {z : Refill.Payment V} {π : V → Rat} {time : Rat}

variable {a : Refill.Episode V} {l : Journal} {endAt : Rat}

def Dated (d : Network.Space V) (pool : List V) (o : V) (left : List V)
    (π : V → Rat) (time b endAt : Rat) (l : Journal) :=
  ∀ e∈l, e.1≤b ∧ time+(b-e.1)≤e.2.1 ∧ e.2.1≤endAt ∧
    e.2.2=Refill.quote d pool o left π e.2.1

theorem at_exit {checks : List Refill.Check} (earlier : time ≤ endAt)
    (u : Refill.OnDates d pool o left π time 0 endAt checks) (b : Rat) :
    Dated d pool o left π time b endAt
      (bookExit b time (Refill.quote d pool o left π time) checks) := by
  intro e m
  rcases List.mem_cons.mp m with h|h
  · rw [h];exact ⟨Rat.le_refl,by dsimp only;grind,earlier,rfl⟩
  · obtain ⟨x,j,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,k,v,f⟩ := u _ j
    exact ⟨by dsimp only;grind,by dsimp only;grind,v,f⟩

theorem Dated.before (w : Dated d pool o a.2.2 π a.1 B endAt l)
    (paid : Refill.Closed d o left π time a) (nominal : time+(b-B) ≤ a.1) (used : B≤b) :
    Dated d pool o left π time b endAt l := by
  intro x m
  obtain ⟨f,g,n,e⟩ := w x m
  exact ⟨by grind,by grind,n,e.trans (paid.observed (by grind)).symm⟩

theorem Dated.finish (w : Dated d pool o left π time b endAt l) (later : endAt ≤ T) :
    Dated d pool o left π time b T l := by
  intro x m
  obtain ⟨f,g,n,e⟩ := w x m
  exact ⟨f,g,Rat.le_trans n later,e⟩

theorem real_debit {m t a0 : Rat}
    (bill : Refill.Recorded d pool vs o left π time r H q a0 m t false z)
    (due : W=Refill.quote d pool o left π time) (b T : Rat) (trim : T≤b-q*r) :
    let l := bookExit b time W z.1.2
    Dated d pool o left π time b z.1.1.1 l ∧
    Transfers b H T (max 0 (z.2.2-(b-q*r)+T)) l ∧
    Transfers b H (b-q*r) z.2.2 l := by
  have off := fun x h => (bill.read x h).1
  rw [due,bill.nextH rfl]
  exact ⟨at_exit bill.real.1.later bill.read _,single_exit off trim _ _ _ _,Transfers.same off _ _ _ _⟩

end OnlineRTSP.Listing

