import Word3.RankPartitionWrite

/-! The charged histogram sweep also emits compact identifiers with the
same equality relation as the new labels. These identifiers can feed the
next row, so no sort or large prefix-address space is needed for A and B. -/

namespace Word3.Rank.Partition
open Word3.Ram Finset
variable {A : Type} [DecidableEq A] {m : Store}
variable {p s w b i j o N acc : ℕ} {xs : List A} {seen : Finset A}
variable {key y : A → ℕ} {R : ℕ → ℕ}

def away (m u : Store) (b P o n : ℕ) := ∀ t, 22 ≤ t →
  (t < b ∨ (b+2*P ≤ t ∧ t < o) ∨ o+n ≤ t) → u t = m t

theorem sweep (I : Store) (r : ℕ) (hs : s ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i+xs.length ≤ b) (hj' : j+xs.length ≤ b)
    (hb : 22 ≤ b) (ho : b+2*(N*p) ≤ o) (ho' : o+xs.length ≤ s)
    (hn : seen.card + xs.length = N) (hnw : N ≤ w) (hc : acc + N^2 ≤ w)
    (fresh : ∀ x ∈ xs, x ∉ seen) (nd : xs.Nodup)
    (kx : ∀ a ∈ xs, key a < N) (ky : ∀ a ∈ xs, y a < p)
    (xData : data m i xs key) (yData : data m j xs y)
    (reg : Reg m p b i j xs.length o (acc + aScore seen (joint p key y)))
    (table : stored m b (N*p) seen (joint p key y) R)
    (repr : Reps (seen.image (joint p key y)) R xs.length N) :
    let final := seen ∪ xs.toFinset
    ∃ out R', Run I r s w (.loop 4 item) m out (xs.length*329+3) ∧
      out 0 = ↑(acc + aScore final (joint p key y)) ∧
      Reps (final.image (joint p key y)) R' 0 N ∧
      (∀ t ∈ seen.image (joint p key y), R' t = R t) ∧
      data out o xs (R' ∘ joint p key y) ∧ stored out b (N*p) final (joint p key y) R' ∧
      preserve m out ∧ away m out b (N*p) o xs.length := by
  induction xs generalizing m i j o seen R with
  | nil =>
    simp only [List.toFinset_nil,Finset.union_empty,List.length_nil]
    exact ⟨m,R,.stop (by omega) (by simpa using reg.left),reg.score,repr,fun _ _ => rfl,
      fun a => a.elim0,table,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    let f := joint p key y
    let v := f x
    let S := insert x seen
    let occ := seen.image f
    let R₁ := indexNext occ R v xs.length
    let a := slot b v
    have hx := fresh x (List.mem_cons_self ..)
    have hlen : S.card + xs.length = N := by
      rw [show S = insert x seen by rfl,card_insert_of_notMem hx]
      simp only [List.length_cons] at hn
      omega
    have hlen' : xs.length < N := by simp only [List.length_cons] at hn;omega
    have hk := kx x (List.mem_cons_self ..)
    have hy := ky x (List.mem_cons_self ..)
    have hv : v < N*p := joint_bound hk hy
    have ha : b ≤ a := Nat.le_add_right _ _
    have ha' : a+1 < b+2*(N*p) := by unfold a slot;omega
    have htab := table v hv
    have hns : S.card ≤ N := by omega
    have hcount : freq seen f v + 1 ≤ w := by
      have he := freq_le seen f v
      simp only [List.length_cons] at hn
      omega
    have hscore : acc + aScore seen f + 2*freq seen f v ≤ w := by
      have hs' := (aScore_le S f).trans (Nat.pow_le_pow_left hns 2)
      rw [show S = insert x seen by rfl, score_insert hx f] at hs'
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left hs' _).trans hc
    obtain ⟨hnew,hold⟩ := reps_update (j := v) repr hlen'
    have hval : R₁ v < N := (hnew.range _ (mem_insert_self _ _)).2
    have hz : freq seen f v = 0 → R₁ v = xs.length := by
      intro hz
      have hnot : v ∉ occ := fun h => (Nat.ne_of_gt (freq_pos.mpr h)) hz
      simp [R₁,indexNext,hnot]
    have hpos : 0 < freq seen f v → m (a+1) = R₁ v := by
      intro h
      have he := freq_pos.mp h
      exact (htab.2 he).trans (congrArg Int.ofNat (hold v he).symm)
    obtain ⟨hX,xsX⟩ := data_cons.mp xData
    obtain ⟨hY,xsY⟩ := data_cons.mp yData
    simp only [List.length_cons] at hi' hj' ho' reg
    obtain ⟨u,ru,gu,cu,pu,ou,fr,changes⟩ := item_run (a := a) I r hs hi hj
      (by omega) (by omega) hb rfl (by omega) (by omega)
      (hk.le.trans hnw) (hlen'.le.trans hnw) hX hY htab.1 hcount hscore reg (hval.le.trans hnw) hz hpos
    have gu' : Reg u p b (i+1) (j+1) xs.length (o+1) (acc + aScore S f) := by
      rw [show S = insert x seen by rfl,score_insert hx f,← Nat.add_assoc]
      exact gu
    have hu : stored u b (N*p) S f R₁ :=
      stored_update hx hb ho table changes cu pu
    have hu' : Reps (S.image f) R₁ xs.length N := by
      rw [show S = insert x seen by rfl,image_insert]
      exact hnew
    have same (t) (ht : 22 ≤ t) (ht' : t < b) : u t = m t :=
      changes _ ht (by omega) (by omega) (by omega)
    have hxsX : data u (i+1) xs key := data_move xsX fun l hl hlu => same _ (by omega) (by omega)
    have hxsY : data u (j+1) xs y := data_move xsY fun l hl hlu => same _ (by omega) (by omega)
    have hfr (a) (hmem : a ∈ xs) : a ∉ S := by
      intro he
      rcases mem_insert.mp he with rfl|ha
      · exact (List.nodup_cons.mp nd).1 hmem
      exact fresh _ (List.mem_cons_of_mem _ hmem) ha
    obtain ⟨out,R',run,score,rep,older,values,state,fr',rest⟩ :=
      ih (i := i+1) (j := j+1) (o := o+1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hlen hfr (List.nodup_cons.mp nd).2
        (fun _ h => kx _ (List.mem_cons_of_mem _ h)) (fun _ h => ky _ (List.mem_cons_of_mem _ h))
        hxsX hxsY gu' hu hu'
    have heq : seen ∪ (x::xs).toFinset = S ∪ xs.toFinset := by
      ext l
      simp [S]
    dsimp only
    rw [heq]
    refine ⟨out,R',?_,score,rep,?_,?_,state,fr.trans fr',?_⟩
    · rw [List.length_cons,Nat.succ_mul,show xs.length*329+329+3 =
          325+(xs.length*329+3)+4 by omega]
      exact .next (by omega) (by rw [reg.left];omega) ru run
    · intro t ht
      exact (older _ (by rw [show S = insert x seen by rfl,image_insert];exact mem_insert_of_mem ht)).trans
        (hold _ ht)
    · apply data_cons.mpr
      have hm : v ∈ S.image f := mem_image_of_mem f (mem_insert_self _ _)
      have head : out o = ↑(R' v) := (rest _ (by omega) (Or.inr (Or.inl ⟨ho,by omega⟩))).trans
        (ou.trans (congrArg Int.ofNat (older _ hm).symm))
      exact ⟨head,values⟩
    intro t ht h
    rw [List.length_cons] at h
    exact (rest _ ht (by omega)).trans (changes _ ht (by omega) (by omega) (by omega))

end Word3.Rank.Partition
