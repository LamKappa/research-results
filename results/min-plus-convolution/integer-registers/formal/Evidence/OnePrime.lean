import MinPlus.Machine

/-! The band itself guarantees that its transform modulus exceeds the
answer. This eliminates multi-prime reconstruction on actual queries. -/
namespace MinPlus.Frame
open RealT4 RealT4.AP

theorem count_map {α} (l : List α) (v : α → Ask) (a : ℕ) :
    (AP.count (l.map v) a : ℤ) =
      total l (fun o => if (v o).1 = a then (1:ℤ) else 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,AP.count_cons,total_cons,Int.natCast_add,ih]
    split <;> simp [add_comm]

variable {f : Frame} {P C : Anchors} {Z : Choices}

def askAt (f : Frame) (P : Anchors) (Z : Choices) (C : Anchors) (o : ℕ) :=
  f.query (o/f.b) (o%f.b) (rd P o) (rd Z o).1 (rd Z o).2 (rd C o)

theorem fixed_block (hs : f.Safe P Z C) {o : ℕ} (ho : o < f.n) :
    ((askAt f P Z C o).1 / f.R / 2) / f.b = o%f.b := by
  obtain ⟨hp,hx,_,hc⟩ := hs o ho
  have hr : 0 < f.R := by omega
  simp only [askAt,query]
  rw [Nat.mul_comm _ f.R,Nat.mul_add_div hr,Nat.div_eq_of_lt hc, Nat.add_zero,
    Nat.mul_comm _ 2,Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt hx,Nat.add_zero,
    f.div_a hp]

theorem occurrences (hs : f.Safe P Z C) (a : ℕ) :
    AP.count (f.requests P Z C) a ≤ f.N := by
  let t := a/f.R/2/f.b
  let v := askAt f P Z C
  suffices h : ∀ k, k ≤ f.N → AP.count ((List.range (k*f.b)).map v) a ≤ k from
    h f.N le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hx : AP.count ((List.range f.b).map fun j => v (k*f.b+j)) a ≤ 1 := by
      have hu : ∀ j ∈ List.range f.b, (v (k*f.b+j)).1=a → j=t := by
        intro j hj e
        have hb := List.mem_range.mp hj
        have hi : k*f.b+j < f.n := by
          have hn := Nat.mul_le_mul_right f.b hk
          rw [Nat.succ_mul] at hn
          unfold n; omega
        have he := fixed_block hs hi
        change (v _).1 / _ / _ / _ = _ at he
        rw [e, Nat.mul_comm k, Nat.mul_add_mod,Nat.mod_eq_of_lt hb] at he
        exact he.symm
      apply Int.ofNat_le.mp
      rw [count_map]
      by_cases ht : t ∈ List.range f.b
      · rw [total_unique List.nodup_range ht _ (fun j hj h => ite_eq_right (fun e => h (hu j hj e)))]
        split <;> simp
      · rw [total_zero (fun j hj => ite_eq_right (fun e => ht ((hu j hj e) ▸ hj)))]
        simp
    have hi := ih (by omega)
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    unfold AP.count at *
    rw [List.countP_append]
    exact Nat.add_le_add hi hx

theorem answer_range (hf : f.Good) (hs : f.Safe P Z C)
    {q : Ask} (hq : q ∈ f.requests P Z C) (s h : ℕ) :
    let z := rawAnswer (f.lefts s h) (f.rights s) q 0
    0 ≤ z ∧ z ≤ f.b := by
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hq
  have h₁ := List.mem_range.mp ho
  obtain ⟨hp,hx,hy,hc⟩ := hs o h₁
  obtain ⟨hk,hg⟩ := f.idx h₁
  dsimp only
  rw [raw hf hk hg hp hx hy hc]
  unfold total
  let X := f.U (o%f.b)
  let Y := f.V (o/f.b) (o%f.b)
  let F := fun i => Diag.score X Y s i = Diag.score X Y s (rd P o) ∧
      dig s (X i) = (rd Z o).1 ∧ dig s (Y i) = (rd Z o).2 ∧ i/2^h = rd C o
  let inst : DecidablePred F := fun i => by unfold F; infer_instance
  have hstat := Diag.indicator_stats (List.range f.b) F
  exact ⟨hstat.1,by simpa using hstat.2.1⟩

theorem answer_lt_modulus (hf : f.Good) (hs : f.Safe P Z C)
    {q : Query} (hq : q ∈ tag (f.requests P Z C))
    {p : ℕ} (hp : (f.requests P Z C).length / bandOf q < p) (s h : ℕ) :
    let z := rawAnswer (f.lefts s h) (f.rights s) (bare q) 0
    0 ≤ z ∧ z < p := by
  have hq' : bare q ∈ f.requests P Z C := by simpa using List.mem_map_of_mem (f:=bare) hq
  have hz := answer_range hf hs hq' s h
  have hb : bandOf q ≤ f.N :=
    (of_decide_eq_true (band_hit q)).1.trans ((slot_lt hq).trans_le (occurrences hs q.1))
  have hd : 0 < bandOf q := by unfold bandOf; positivity
  have hsize : f.b ≤ (f.requests P Z C).length / bandOf q := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm f.b]
    simpa [requests,n] using Nat.mul_le_mul_right f.b hb
  exact ⟨hz.1,hz.2.trans_lt (Int.ofNat_lt.mpr (hsize.trans_lt hp))⟩

end MinPlus.Frame
