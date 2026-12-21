import Word3.RankFlagAction

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {p k s w ptr n x v : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {P : J.Final} {m : Store} {i : Fin J.total} {mark : Bool}

theorem use_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w) (room : J.tmp+J.power ≤ s)
    (state : J.State J.l J.t P m) (iter : Iterator ptr (n+1) m) (ht : ptr < s) (hn : n ≤ w)
    (index : if mark then ptr = i.val else ptr < s ∧ m ptr = i.val)
    (hx : J.fullKey P (J.all i) = x) (read : m (J.tmp+x) = v) (hv : v < w) :
    ∃ out, Run I r s w (useKey k mark) m out 309 ∧ Iterator (ptr+1) n out ∧
      out (J.whereAt mark i.val x) = ↑(counter mark v) ∧
      ∀ z, 22 ≤ z → z ≠ J.whereAt mark i.val x → out z = m z := by
  have ord := reg.order
  have hf : J.flags + J.total = J.M := by unfold flags;have := reg.full;omega
  have hh : J.O ≤ J.flags := Nat.le_add_right _ _
  have hb : x < J.power := hx ▸ key_bound (J := J) (P := P) (J.all i)
  have hlow : 22 ≤ J.whereAt mark i.val x := by unfold whereAt;split <;> omega
  have hhigh : J.whereAt mark i.val x < s := by unfold whereAt;split <;> omega
  obtain ⟨u,ru,h2,fu⟩ := fetch_run (i := i) I r reg.short (by omega) (by omega) iter.pos index
  have st := state.move (u := u) valid reg (fun _ hi => fu _ (by unfold static at hi;omega))
  obtain ⟨y,ry,h6,h7,fy⟩ :=
    lookup_run I r reg room st h2 hx ((fu _ (by omega)).trans read) hv.le
  have keep (j) (hj : j < 2 ∨ 7 < j) : y j = m j :=
    (fy _ (by omega)).trans (fu _ (by omega))
  have it : Iterator ptr (n+1) y :=
    ⟨(keep _ (by decide)).trans iter.pos,(keep _ (by decide)).trans iter.left,
      (keep _ (by decide)).trans iter.one⟩
  obtain ⟨z,rz,iz,z6,z7,fz⟩ :=
    adjust_run I r reg room mark it ht hn ((fy _ (by decide)).trans h2) h6 h7
      ((keep _ (by omega)).trans state.fixed.saved.flags) hb hv
  let a := J.whereAt mark i.val x
  let out := set z a (↑(counter mark v) : ℤ)
  have wr : Run I r s w (.atom (.store 6 7)) z out 16 := by
    have rr := atom_value (I := I) (m := z) (i := .store 6 7) (z := ↑(counter mark v))
      (s := s) (w := w) (r := r) (by simp only [Instr.access,z6,Int.toNat_natCast];omega)
      z7 (read_nat (by unfold counter;split_ifs <;> omega))
    simpa only [Instr.dest,z6,Int.toNat_natCast] using rr
  refine ⟨_,.seq ru (.seq ry (.seq rz wr)),?_,set_same _ _ _,fun _ h₁ h₂ =>
    (set_ne _ _ h₂).trans ((fz _ h₁).trans (keep _ (by omega)))⟩
  exact ⟨(set_ne _ _ (by unfold a;omega)).trans iz.pos,
    (set_ne _ _ (by unfold a;omega)).trans iz.left,(set_ne _ _ (by unfold a;omega)).trans iz.one⟩

end Word3.Rank.Deploy.Job
