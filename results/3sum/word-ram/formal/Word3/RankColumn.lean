import Word3.RankScatterRows

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam Scatter Collision Packed
variable {p k a b s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a b}
variable {m u : Store} {z : Frame J.dim (k+k)}

abbrev Column (p k : ℕ) := Option (PairType p k)

def col (t : Column p k) : ℕ := t.elim 0 off

theorem col_lt (t : Column p k) : col t < stride p k := by
  cases t with
  | none => exact stride_pos p k
  | some t => exact off_bound t

theorem col_inj : Function.Injective (col (p := p) (k := k)) := by
  intro t u h
  cases t with
  | none =>
    cases u with
    | none => rfl
    | some u => simp [col,off] at h;omega
  | some t =>
    cases u with
    | none => simp [col,off] at h
    | some u =>
      change off t = off u at h
      unfold off choices at h
      have e := (Partition.joint_unique (pack_lt _) (pack_lt _)).mp (Nat.add_left_cancel h)
      exact congrArg some (Prod.ext ((packed_eq _ _).mp e.1) ((packed_eq _ _).mp e.2))

def outputValue (entry : Record p k) (t : Column p k) : ℕ :=
  t.elim (pack entry.target) entry.counts

def rawRead (J : Job p k) (P : Plan p J.dim a b) (z : Frame J.dim (k+k))
    (t : Column p k) (x : ℤ) (j : ℕ) : ℤ :=
  if hj : j < p^a then
    ↑(outputValue (CellRam.row J.D P z x ((Numbering.labels p a).symm ⟨j,hj⟩)) t)
  else 0

def grid (J : Job p k) (a K : ℕ) (t : Column p k) : Grid where
  n := p^a
  step := t.elim 0 (fun _ => 1)
  width := stride p k
  offset := col t
  base := t.elim (J.types+J.x.a+J.x.b) (fun _ => J.work a+K)
  bias := J.x.a+J.x.b
  scale := t.elim 1 (fun _ => p^J.h)

def supplied (J : Job p k) (P : Plan p J.dim a b) (z : Frame J.dim (k+k))
    (K : ℕ) (t : Column p k) (m : Store) : Prop :=
  match t with
  | none => J.typed z m
  | some t => ∀ i ∈ primaries J.x.C, ∀ e : Dig p a,
    m (J.work a+K+i.val*p^J.h+(Numbering.labels p a e).val) =
      ↑((CellRam.row J.D P z (J.x.C i) e).counts t)

omit hp in
theorem lengths (J : Job p k) : (unique J.x.C).length = J.targets := List.length_map _

theorem supplied.source {t : Column p k} (table : J.supplied P z K t m)
    (valid : J.Valid) (cap : J.Capacity s w K reserve) (ha : a ≤ J.h) :
    (J.grid a K t).Source m J.recordsBase s (unique J.x.C)
      (primaryIndex J.x.C) (J.rawRead P z t) := by
  have ord := cap.reg.order
  have hs := cap.all valid ha
  have lower : J.types+J.total = J.weights := rfl
  have size : J.total = J.x.a+J.x.b+J.x.c := rfl
  have line : J.recordsBase+(unique J.x.C).length*p^a*stride p k = J.work a := by
    rw [J.lengths]
  intro x hx j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have index := primary_index _ _ hi
  change j < p^a at hj
  let e := (Numbering.labels p a).symm ⟨j,hj⟩
  cases t with
  | none =>
    have data : J.typed z m := table
    have read := data ⟨J.x.a+J.x.b+i.val,by omega⟩
    rw [read_target] at read
    simp only [grid,Grid.origin,index,Option.elim,mul_one,mul_zero,add_zero,
      rawRead,dite_eq_left hj,outputValue,CellRam.row] at read ⊢
    exact ⟨by omega,Or.inl (by omega),by simpa only [Nat.add_assoc] using read⟩
  | some t =>
    have hj' := hj.trans_le (Nat.pow_le_pow_right hp.out.pos ha)
    have hi' := Nat.mul_le_mul_right (p^J.h) i.isLt
    rw [Nat.succ_mul] at hi'
    have read := table i hi e
    have he : (Numbering.labels p a e).val = j := by simp [e]
    rw [he] at read
    simp only [grid,Grid.origin,index,Option.elim,mul_one,rawRead,dite_eq_left hj,outputValue]
    exact ⟨by omega,Or.inr (by omega),read⟩

end Word3.Rank.Deploy.Job
