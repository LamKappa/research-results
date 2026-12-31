import BOne.MainInvocation

/- Adapted from Word3/MainProduce.lean in W1 for the B1 integer design. -/

/-! One program prepares, runs and reads the corrected values for each
scheduled request. The physical column copy and final signed decoder
are included in the same RAM execution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {a : Index T w N K}

def budget (j : Turn T w N K) := (inst j).a+(inst j).b+0+cost j.x
def decoding (j : Turn T w N K) := budget j + width j.x + width j.x

theorem produce (A : Terminal T w (U κ p w)) (N : ℕ) :
    Does (stage T w N A.K) (fun a => budget (parent a)) ((batch T w N A.K).Produced output) := by
  have h : Does (stage T w N A.K) (fun a => lsize a+rsize a+0+work a)
      ((batch T w N A.K).Produced output) := by
    refine (install T w N A.K).seq (invocation A N) (fun _ => rfl) (fun _ => rfl)
      (fun _ z => z.1) ?_
    intro a D s y z r done out
    have keep := done.2.trans (written_shield out)
    have here : Written a (view (parent a) y) (view (parent a) z) := out.1
    have live := (stage_active r).shield keep
    exact ⟨live,here.column,Shield.protect keep,site_low _,
      (site_fit (parent a)).trans
        ((before_end (data a) 4 (by decide)).trans live.good.enter.room)⟩
  exact h

theorem decode (A : Terminal T w (U κ p w)) (N : ℕ) :
    Does (active T w N A.K) decoding (batch T w N A.K).Final :=
  (batch T w N A.K).run_buffered output (L:=budget) (buffer T w N A.K)
    (produce A N)

theorem decode_frame (r : (batch T w N K).Final j D s y) :
    ∀ i, i < 20 ∨ Setup.front j.x ≤ i ∧ saved j i → y i = s i := by
  intro i h
  have out : i < weight j.x ∨ place 8 j ≤ i := by
    rcases h with l|⟨_,l|l⟩
    · exact .inl (l.trans_le (head_size j))
    · exact .inl (low l)
    · exact .inr l
  have e := map_end j.x j.1.cols
  apply r.2 i h
  · rcases out with l|l
    · exact .inl (l.trans_le (weight_le j (by decide : 1≤4)))
    · exact .inr ((Nat.add_le_add_left e.1 _).trans
        ((next_ptr j.x (by decide : 4<8)).trans l))
  · rcases out with l|l
    · exact .inl (l.trans_le (weight_le j (by decide : 1≤7)))
    · exact .inr ((Nat.add_le_add_left e.2.2 _).trans
        ((next_ptr j.x (by decide : 7<8)).trans l))

structure Decoded (j : Turn T w N K) (D : Device) (s y : Store) : Prop where
  good : Core j D y
  output : Bins.Decoded T j.x.inst j.x.n j.q (ptr j.x 7) y
  saved : tailSafe j s y

theorem computed (A : Terminal T w (U κ p w)) (N : ℕ) :
    Does (active T w N A.K) decoding Decoded := by
  apply (decode A N).imp
  intro j D s y h r
  have e := decode_frame r
  refine ⟨h.good.move ?_,r.1,?_⟩
  · rintro i (lo|lo) hk
    · exact e i (.inl lo)
    · exact e i (.inr ⟨lo,.inl hk⟩)
  · exact fun i hi => e i (.inr ⟨(lower j 8).trans hi,.inr hi⟩)

end BOne.Main
