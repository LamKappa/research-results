import Word3.RankFlagUse

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Finset
variable {p k s w ptr : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {P : J.Final} {m u : Store} {xs : List ℤ} {U : Finset ℤ}

def histogram (J : Job p k) (key : ℤ → ℕ) (U : Finset ℤ) (m : Store) : Prop :=
  ∀ j < J.power, m (J.tmp+j) = ↑(freq U key j)

def inner (J : Job p k) (m u : Store) :=
  ∀ j, 22 ≤ j → j < J.tmp → u j = m j

theorem inner.frame (h : J.inner m u) : J.persistent m u := fun _ hi hu _ => h _ hi hu

theorem fill_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (room : J.tmp+J.power ≤ s) (key index : ℤ → ℕ)
    (state : J.State J.l J.t P m) (iter : Iterator ptr xs.length m)
    (base : 22 ≤ ptr) (top : ptr+xs.length ≤ J.tmp) (pos : data m ptr xs index)
    (length : U.card + xs.length ≤ J.n) (nd : xs.Nodup)
    (sep : ∀ a ∈ xs, a ∉ U) (stored : J.histogram key U m)
    (seen : ∀ a ∈ xs, ∃ i : Fin J.total, index a = i.val ∧ J.fullKey P (J.all i) = key a) :
    ∃ out, Run I r s w (.loop 1 (useKey k false)) m out (xs.length*313+3) ∧
      J.histogram key (U ∪ xs.toFinset) out ∧ J.inner m out := by
  have ord := reg.order
  have nw : J.n < w := by have := reg.idEnd;omega
  induction xs generalizing m U ptr with
  | nil =>
    refine ⟨m,?_,by simpa using stored,fun _ _ _ => rfl⟩
    exact .stop (by omega) (by simpa using iter.left)
  | cons a xs ih =>
    have hmem : a ∉ U := sep a List.mem_cons_self
    obtain ⟨i,hp,he⟩ := seen a List.mem_cons_self
    have hx : key a < J.power := he ▸ key_bound (J := J) (P := P) (J.all i)
    obtain ⟨first,rest⟩ := data_cons.mp pos
    rw [hp] at first
    rw [List.length_cons] at iter top length ⊢
    have f := freq_le U key (key a)
    obtain ⟨u,ru,iu,read,frame⟩ := use_run (mark := false) (i := i) I r valid reg room
      state iter (by omega) (by omega) ⟨by omega,first⟩ he (stored _ hx) (by omega)
    have keep : J.inner m u := fun j hi hu => frame _ hi
      (by change j ≠ J.tmp+key a;omega)
    have new : J.histogram key (insert a U) u := by
      intro j hj
      rw [freq_insert hmem]
      by_cases hh : key a = j
      · subst j
        rw [ite_eq_left rfl]
        exact read
      rw [ite_eq_right hh,Nat.add_zero]
      exact (frame _ (by omega) (by change J.tmp+j ≠ J.tmp+key a;omega)).trans (stored _ hj)
    have hnd := List.nodup_cons.mp nd
    have distinct : ∀ z ∈ xs, z ∉ insert a U := by
      intro z hz h
      rcases mem_insert.mp h with rfl|h'
      · exact hnd.1 hz
      exact sep _ (List.mem_cons_of_mem _ hz) h'
    obtain ⟨out,rr,hdone,hfixed⟩ := ih (U := insert a U)
      (keep.frame.state valid reg state) iu (by omega) (by omega)
      (data_move rest (fun _ hi hu => keep _ (by omega) (by omega)))
      (by rw [card_insert_of_notMem hmem];omega) hnd.2 distinct new
      (fun z hz => seen _ (List.mem_cons_of_mem _ hz))
    refine ⟨_,?_,?_,fun _ hi hu => (hfixed _ hi hu).trans (keep _ hi hu)⟩
    · rw [show (xs.length+1)*313+3 = 309 + (xs.length*313+3) + 4 by omega]
      exact .next (by omega) (by rw [iter.left];omega) ru rr
    · rw [List.toFinset_cons,union_insert,← insert_union]
      exact hdone

end Word3.Rank.Deploy.Job
