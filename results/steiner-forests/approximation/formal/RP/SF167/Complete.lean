import RP.SF167.SyncFinal
import RP.SF167.Envelope

namespace Tempo.Report
open R67 R67.Input QCode Stack Source
noncomputable section

theorem to_stack {I : Type} {s b : I → ℕ} {x y : I → Word}
    (h : Joint.Operational s b x y) :
    ∃ c : Cmd, ∃ e : ℕ, ∀ i,Complete c (encode (x i)) (encode (y i))
       (min ((b i+2)^e) (((encode (x i)).length+2)^e)) := by
  obtain ⟨_,c,_,_,e,hc⟩ := h
  exact ⟨lower c,e,fun i => (hc i).2.2.2⟩

def scale (x : Tape) (n k : ℕ) := min ((n+2)^k) ((x.length+2)^k)
structure Executes (solve price quota draw : Cmd) (k : ℕ) (p : Sheet) : Prop where
  answer : Complete solve (encode p.supply) (encode (word p.answer))
    (scale (encode p.supply) p.bits k)
  linear : Complete price (encode p.supply) (Sparse.encode p.a)
    (scale (encode p.supply) p.bits k)
  budget : Complete quota (encode p.supply) (encode (word (Sparse.bits p.a)))
    (scale (encode p.supply) p.bits k)
  one : ∀ j : Fin (2^Sparse.bits p.a),
    let ins := encode (Toss.seeded p j).input
    Complete draw ins (encode (word (Sparse.draw p.a j.val))) (scale ins p.bits k)

theorem monotone {i j n : ℕ} (h : i≤j) (x : Tape) :
    scale x n i ≤ scale x n j :=
  min_le_min (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem whole :
    ∃ solve print count sample : Cmd,∃ k : ℕ,∀ p : Sheet,
      Executes solve print count sample k p ∧ quality p ∧
      Sparse.bits p.a ≤ p.a.edges.length*(430+8*widthOf (Sparse.extent p.a)) := by
  obtain ⟨a,i,ha⟩ := to_stack Joint.deterministic
  obtain ⟨b,j,hb⟩ := Sheet.wire
  obtain ⟨c,u,hc⟩ := to_stack Joint.seedCount
  obtain ⟨e,v,he⟩ := to_stack Joint.drawing
  refine ⟨a,b,c,e,i+j+u+v,fun p => ⟨?_,correct p,Sparse.budget _⟩⟩
  refine ⟨more (ha p) (monotone (i:=i) (by omega) _),
    more (hb p) (monotone (i:=j) (by omega) _),
    more (hc p) (monotone (i:=u) (by omega) _),?_⟩
  intro t
  have h := he (Toss.seeded p t)
  rw [Toss.output,Toss.requested] at h
  exact more h (monotone (i:=v) (by omega) _)

end
end Tempo.Report
