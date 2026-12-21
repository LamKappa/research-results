import Word3.RankBucketRam

/-! A and B for the same candidate. The remaining C program has to
satisfy its own Run contract only on candidates which pass these screens. -/

namespace Word3.Rank.BinData
open Word3.Ram Partition ScanRam
variable {A : Type} [DecidableEq A] {p d h l h' l' k s w base K n : ℕ} [Fact p.Prime]
variable {P : Plan p d h l} {D : Data A p d} {S : Shared} {L R C : Side A}
variable {Q : Index p d K → Plan p d h' l'} {checks : Checks (Index p d K)} {U : Payload}

theorem second_evaluation (I : Store) (r : ℕ) (H : Prepared D P S L R C base k K s w n)
    (hk : 0 < k) (href : ∀ i, P.Refines (Q i) (menu p d K i))
    (second : ∀ i, checks.second.value i = D.bucket (Q i) k)
    (input : ∀ m, U.data m → ∀ j < FieldRam.height p d K,
      Ready m D S L R C (menu p d K (FieldRam.atRow p d K j)) base j)
    (frame : ∀ m u, U.data m → ProtectedSide S k (tripleEnd S L R C p k) m u → U.data u) :
    Evaluates (menuContext p d K checks U) I r s w (evalB L R C p k d)
      checks.second checks.first.Pass := by
  intro j hj _ m hm
  obtain ⟨out,time,run,ht,he,hf⟩ := run_three I r H hk hj (input m hm.data j hj)
    hm.curr (href (FieldRam.atRow p d K j))
  refine ⟨out,time,run,ht,?_,frame _ _ hm.data hf,fun i hi hi' => hf i (Or.inl ⟨hi,hi'⟩)⟩
  rw [second]
  exact he

theorem assemble_scan (I : Store) (r : ℕ) (H : Prepared D P S L R C base k K s w n)
    (hk : 0 < k) (href : ∀ i, P.Refines (Q i) (menu p d K i))
    (first : ∀ i, checks.first.value i = D.collision (Q i))
    (second : ∀ i, checks.second.value i = D.bucket (Q i) k)
    (scores : L.loc.len^2 + R.loc.len^2 ≤ w)
    (input : ∀ m, U.data m → ∀ j < FieldRam.height p d K,
      Ready m D S L R C (menu p d K (FieldRam.atRow p d K j)) base j)
    (frame : ∀ m u, U.data m → ProtectedSide S k (tripleEnd S L R C p k) m u → U.data u)
    (last : Evaluation) (hc : Evaluates (menuContext p d K checks U) I r s w last
      checks.third checks.Reached) :
    Evaluations (menuContext p d K checks U) I r s w
      ⟨Partition.evaluator p L R,evalB L R C p k d,last⟩ := by
  have pre : Partition.Prepared D P S L R K s w :=
    ⟨H.setA,H.setB,H.Aok.keys,H.Bok.keys,H.Aok.descriptor,H.Bok.descriptor,H.Aok.pos,
      H.Bok.pos,H.endRows,H.Aok.word,H.Aok.prime,scores⟩
  refine ⟨?_,second_evaluation I r H hk href second input frame,hc⟩
  intro j hj _ m hm
  have hinput : supplied D S L R K m :=
    ⟨(input m hm.data j hj).a.resident,(input m hm.data j hj).b.resident,
      fun i hi => ⟨(input m hm.data i hi).a.entry,(input m hm.data i hi).b.entry⟩⟩
  obtain ⟨u,run,hscore,pr,preserve⟩ := both I r pre hinput hj hm.curr
    (href (FieldRam.atRow p d K j))
  refine ⟨u,_,run,le_rfl,?_,frame _ _ hm.data ?_,pr⟩
  · simp only [menuContext,first];exact hscore
  have hT := H.Aok.lo
  have hleft : top S L p ≤ finishAt S L p k := by unfold finishAt endAt outBase;omega
  have hright : top S R p ≤ finishAt S R p k := by unfold finishAt endAt outBase;omega
  intro i hi
  unfold tripleEnd at hi
  rcases hi with h|h
  · exact pr _ h.1 h.2
  · exact preserve i (by omega) (by omega)

end Word3.Rank.BinData
