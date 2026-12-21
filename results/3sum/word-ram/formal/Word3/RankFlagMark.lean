import Word3.RankFlagFill

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Finset
variable {p k s w ptr n : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {P : J.Final} {m u : Store} {U : Finset ℤ} {key : ℤ → ℕ}

def spared (J : Job p k) (ptr n : ℕ) (m u : Store) :=
  ∀ i, 22 ≤ i → i < J.flags+ptr ∨ J.flags+ptr+n ≤ i → u i = m i

theorem spared.frame (h : J.spared ptr n m u) (reg : J.Regions s w)
    (hs : ptr+n ≤ J.total) : J.persistent m u := by
  have := reg.full
  exact fun _ hi _ he => h _ hi (by unfold flags;omega)

theorem mark_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (room : J.tmp+J.power ≤ s) (state : J.State J.l J.t P m) (iter : Iterator ptr n m)
    (size : ptr+n ≤ J.total) (hu : U.card ≤ J.n) (stored : J.histogram key U m) :
    ∃ out, Run I r s w (.loop 1 (useKey k true)) m out (n*313+3) ∧
      (∀ i : Fin J.total, ptr ≤ i.val → i.val < ptr+n →
        out (J.flags+i.val) = ↑(counter true (freq U key (J.fullKey P (J.all i))))) ∧
      J.spared ptr n m out := by
  have ord := reg.order
  have nw : J.n < w := by have := reg.idEnd;omega
  have hf : J.flags + J.total = J.M := by unfold flags;have := reg.full;omega
  have hh : J.O ≤ J.flags := Nat.le_add_right _ _
  induction n generalizing m ptr with
  | zero =>
    exact ⟨_,.stop (by omega) (by simpa using iter.left),fun _ hi hj => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    let i : Fin J.total := ⟨ptr,by omega⟩
    have hk := key_bound (J := J) (P := P) (J.all i)
    have hsize := (freq_le U key (J.fullKey P (J.all i))).trans hu
    obtain ⟨u,ru,iu,read,frame⟩ := use_run (mark := true) (i := i) I r valid reg room
      state iter (by omega) (by omega) rfl rfl (stored _ hk) (hsize.trans_lt nw)
    have only (j) (hj : 22 ≤ j) (he : j ≠ J.flags+ptr) : u j = m j := frame j hj he
    have keep : J.spared ptr 1 m u := fun _ hj he => only _ hj (by omega)
    have stable := (keep.frame reg (by omega)).state valid reg state
    have hist : J.histogram key U u := fun j hj =>
      (only _ (by omega) (by omega)).trans (stored _ hj)
    obtain ⟨out,rr,values,hout⟩ := ih stable iu (by omega) hist
    refine ⟨_,?_,?_,fun j hj he => (hout j hj (by omega)).trans (only _ hj (by omega))⟩
    · rw [show (n+1)*313+3 = 309 + (n*313+3) + 4 by omega]
      exact .next (by omega) (by rw [iter.left];omega) ru rr
    intro z hz hz'
    by_cases he : z.val = ptr
    · have : z = i := Fin.ext he
      subst z
      have hv : i.val = ptr := rfl
      exact (hout (J.flags+i.val) (by omega) (by omega)).trans read
    exact values z (by omega) (by omega)

end Word3.Rank.Deploy.Job
