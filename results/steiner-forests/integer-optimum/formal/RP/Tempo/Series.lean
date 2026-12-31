import RP.Tempo.Labels
namespace Tempo
open Finset QCode Tickets

section
variable {α β : Type} [QCode α] [QCode β] (m : Scale)

theorem smaller_set {A B : Finset α} (hs : B ⊆ A) :
    room m B ≤ room m A*(4+2*room m A) := by
  have hb : B.serial.length ≤ room m A := by
    rw [length_serial]
    exact (card_le_card hs).trans ((length_serial A).ge.trans (room.count m A.serial))
  exact (room.total m (l:=B.serial) (x:=room m A) fun _ ha =>
    room.member m (l:=A.serial) (mem_serial.mpr (hs (mem_serial.mp ha)))).trans
    (Nat.mul_le_mul_right _ hb)

variable [DecidableEq α] [DecidableEq β]
omit [QCode α] in
theorem channel_sub (Y : Finset β) (f : β → Finset α) (z : Selection α) (a : α) :
    channel Y f z a ⊆ Y := by
  intro b hb
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hb
  have he := List.mem_toFinset.mp hu
  exact (mem_filter.mp (mem_serial.mp (List.take_subset _ _ he))).1

def pageLimit (m : Scale) (A : Finset α) (Y : Finset β) :=
  room m A * (4+2*(4+2*room m A + room m Y*(4+2*room m Y)))

theorem page_bound {A : Finset α} (Y : Finset β) (f : β → Finset α) {z : Selection α}
    (hz : z.kept ⊆ A) : room m (showOne Y f z) ≤ pageLimit m A Y := by
  have hb : (showOne Y f z).serial.length ≤ room m A := by
    rw [length_serial]
    exact card_image_le.trans ((card_le_card hz).trans ((length_serial A).ge.trans
      (room.count m A.serial)))
  refine (room.total m (l:=(showOne Y f z).serial)
    (x:=4+2*room m A+room m Y*(4+2*room m Y)) ?_).trans (Nat.mul_le_mul_right _ hb)
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_serial.mp he)
  have h1 : room m a ≤ room m A :=
    room.member m (l:=A.serial) (mem_serial.mpr (hz ha))
  have h2 := smaller_set m (channel_sub Y f z a)
  exact (room.pair_le ..).trans (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ h1) _) h2)

theorem sequence_bound (A : Finset α) (Y : Finset β) (f : β → Finset α)
    (k d : ℕ) (ts : List ℕ) :
    room m (ts.foldr (write A Y f k d) []) ≤ ts.length*(4+2*pageLimit m A Y) := by
  have hlen := report_count A Y f k d ts
  apply (room.total m (x:=pageLimit m A Y) ?_).trans
  · rw [hlen]
  intro e he
  rw [written] at he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  apply page_bound
  generalize ts.length = r at hz
  induction r with
  | zero => simp [series] at hz
  | succ n ih =>
    rw [series] at hz
    rcases List.mem_cons.mp hz with rfl|he
    · cases k with
      | zero => exact Subset.rfl
      | succ k =>
        rw [Tickets.select]
        exact Subset.trans inter_subset_left (Subset.trans inter_subset_left (filter_subset ..))
    exact ih he
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    {m : Scale} {x : I → Word} {C : ∀ i, Finset (A i)}
    {Y : ∀ i,Finset (B i)} {f : ∀ i,B i → Finset (A i)}

theorem Ready.series (hc : Ready m x C) (hy : Ready m x Y) (hf : CanCall m x f)
    (k d : ℕ) : Ready m x (fun i =>
      (Tickets.series (C i) ((Y i).image (f i)) k (2*d) (steps (C i).card d)).map
        (showOne (Y i) (f i))) := by
  have ht := hc.clock d
  have hs := hy.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul hy.space))
  have hp := ((Small.const _ 4).add ((Small.const _ 2).mul hc.space)).add hs
  have hb := hc.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul hp))
  have hw := ht.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul hb))
  let p := fun i => write (C i) (Y i) (f i) k (2*d)
  have he : Tame m x (fun _ => []) (fun i => tickList (C i) d) p := by
    apply Small.mono (hw.pull (Tail.i (l:=fun i => tickList (C i) d)))
    intro t
    exact (sequence_bound m _ _ _ _ _ t.t).trans (Nat.mul_le_mul_right _ t.sub.length_le)
  have h := ht.induct (Ready.nil m x (fun i => Page (A i) (B i))) he
    (fun r a _ _ hl _ => write_step (hc.via r) (hy.via r) (hf.via r) k (2*d) (T:=a) hl)
  apply h.change
  intro i
  dsimp only [p]
  rw [written,ticks]
end Tempo
