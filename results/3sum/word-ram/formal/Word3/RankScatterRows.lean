import Word3.RankScatterGrid

namespace Word3.Rank.Deploy.Scatter.Grid
open Word3.Ram DotRam Partition
variable {s w ptr dst : ℕ} {m : Store} {G : Grid}
variable {xs : List ℤ} {index : ℤ → ℕ} {val : ℤ → ℕ → ℤ}

def atCell (G : Grid) (dst i j : ℕ) := address dst G.width G.offset (i*G.n+j)

def Placed (G : Grid) (m : Store) (dst : ℕ) (xs : List ℤ) (val : ℤ → ℕ → ℤ) :=
  ∀ i : Fin xs.length, ∀ j < G.n, m (G.atCell dst i.val j) = val (xs.get i) j

def Source (G : Grid) (m : Store) (dst s : ℕ) (xs : List ℤ)
    (index : ℤ → ℕ) (val : ℤ → ℕ → ℤ) :=
  ∀ x ∈ xs, ∀ j < G.n,
    let i := G.origin (index x)+j*G.step
    i < s ∧ (i < dst ∨ dst+xs.length*G.n*G.width ≤ i) ∧ m i = val x j

theorem atCell_succ (G : Grid) (dst i j : ℕ) :
    G.atCell dst (i+1) j = G.atCell (dst+G.n*G.width) i j := by
  unfold atCell address
  ring

theorem grid_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hptr : 60 ≤ ptr) (hend : ptr+xs.length ≤ dst)
    (hd : dst+xs.length*G.n*G.width ≤ s)
    (hn : 0 < G.n) (hbase : 22 ≤ G.base) (hstep : G.step ≤ 1)
    (hw : G.offset < G.width) (reg : G.Reg m ptr dst xs.length)
    (ids : data m ptr xs (fun x => G.bias + index x))
    (read : G.Source m dst s xs index val) (safe : Word3.Ram.Fits w m) :
    ∃ out, Run I r s w gridCode m out (xs.length*(G.n*105+130)+3) ∧
      G.Placed out dst xs val ∧ frame m out dst (xs.length*G.n) G.width G.offset := by
  induction xs generalizing ptr dst m with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨m,.stop (by omega) (by simpa using reg.count),fun i => i.elim0,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨hptr₀,hrest⟩ := data_cons.mp ids
    rw [List.length_cons] at reg hd hend ⊢
    rw [Nat.succ_mul,add_mul] at hd
    have old (a) (ha : a ∈ x::xs) (j) (hj : j < G.n) := read a ha j hj
    have first : readable dst (G.origin (index x)) G.n G.width G.step s := by
      intro j hj
      obtain ⟨h0,h1,_⟩ := old x List.mem_cons_self j hj
      rw [List.length_cons,Nat.succ_mul,add_mul] at h1
      exact ⟨h0,by omega⟩
    obtain ⟨u,ru,reg',values,fu⟩ :=
      row_run I r hs hptr (by omega) hptr₀ reg safe hn hbase hstep hw (by omega) (by omega) first
    have guard := fu.outside hw
    have ids' := data_move (u := u) hrest (fun _ hi hu => guard.middle (by omega) (by omega))
    have input : G.Source u (dst+G.n*G.width) s xs index val := by
      intro a ha j hj
      obtain ⟨h0,h1,h2⟩ := old a (List.mem_cons_of_mem _ ha) j hj
      rw [List.length_cons,Nat.succ_mul,add_mul] at h1
      have hlow : 22 ≤ G.origin (index a) := hbase.trans (Nat.le_add_right _ _)
      exact ⟨h0,by omega,(guard.middle (by omega) (by omega)).trans h2⟩
    obtain ⟨out,ro,placed,fo⟩ := ih (by omega) (by omega) (by omega) reg' ids' input (ru.safe safe)
    rw [Nat.succ_mul,show xs.length*(G.n*105+130)+(G.n*105+130)+3 =
      G.n*105+126 + (xs.length*(G.n*105+130)+3) + 4 by omega]
    refine ⟨_,.next (by omega) (by rw [reg.count];omega) ru ro,?_,?_⟩
    · intro i j hj
      cases i using Fin.cases with
      | zero =>
        have h₀ : G.atCell dst 0 j = address dst G.width G.offset j := by
          simp [atCell]
        have hl : 22 ≤ address dst G.width G.offset j := by unfold address;omega
        change out (G.atCell dst 0 j) = val x j
        rw [h₀,(fo.outside hw).middle hl (Or.inl (address_lt _ hw hj)),values _ hj]
        exact (old x List.mem_cons_self j hj).2.2
      | succ i =>
        rw [Fin.val_succ,atCell_succ]
        exact placed i j hj
    · rw [Nat.succ_mul,Nat.add_comm (xs.length*G.n)]
      exact frame.combine fu (fun _ _ => rfl) fo

end Word3.Rank.Deploy.Scatter.Grid
