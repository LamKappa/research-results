import Word3.LinkPush

/-! Read the old head from the directory and perform a constant-size
extension of the physical occurrence chains before updating the trie. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def read := Code.seq Batch.load Trie.get

theorem read_run (r : Space D s C B d N) (hi : i < N)
    (a : Batch.Data D d N code label) (rec : Batch.Installed m s N code label)
    (args : Batch.Args B d s i t m) (h : Index C B d N code (i+1) t m) :
    tmp.Ends D read m (923+1989*d) fun y =>
      y 5 = heads N code (i+1) (code i) ∧ Batch.Args B d s i t y ∧
      ∀ j ≥ 6, y j = m j := by
  have hs := r.tree.starts
  have hb := r.tree.separate
  obtain ⟨n,run,hx,hd,_,hn,f⟩ := Batch.load_one r.tree a rec hi args
  have rg : region B t m n := fun j hj _ => f _ (.inr (by omega))
  have cap : t.top + d ≤ 1+N*d := by
    have ha := h.cap
    rw [Nat.succ_mul] at ha
    omega
  have req : Request D B t (code i) d n :=
    ⟨r.tree.space.widen cap,h.valid.of_region rg,hn.base,hn.last,hx,hd,a.codes _ hi,a.keys _ hi⟩
  have hv : value B d t n (code i) = heads N code (i+1) (code i) :=
    (rg.data _).trans (h.data _ (a.keys _ hi))
  have hw : (value B d t n (code i)).natAbs ≤ D.limit := by
    rw [hv]
    exact (heads_goal r.ok.bound d code).fits (i+1) hi _ (a.keys _ hi)
  obtain ⟨y,walk,h5,y0,y1,hf⟩ := lookup req hw
  have ho (j : Nat) (hj : 6 ≤ j) : y j = m j := (hf j hj).trans (f _ (.inr hj))
  rw [read,show 923+1989*d = 522+(400+1989*d)+1 by omega]
  apply (run.seq walk).ends
  exact ⟨h5.trans hv, ⟨y0.trans hn.base,y1.trans hn.last,(ho 6 le_rfl).trans args.index,
    (ho 7 (by decide)).trans args.first,(ho 16 (by decide)).trans args.depth⟩,ho⟩

def extend (N : ℕ) (code : ℕ → ℕ) (i C : ℕ) (m : Store) :=
  let l := entries N code (i+1) (code i)
  writeNode m C i (head l) l.length

theorem extend_other (m : Store) (k : ℕ) (h : k < C ∨ C + 2*(N+1) ≤ k) (hi : i < N) :
    extend N code i C m k = m k :=
  writeNode.outside _ (by unfold row;omega)

theorem extend_zero (m : Store) :
    extend N code i C m C = m C := writeNode.outside _ (by unfold row;omega)

theorem extend_chains (hi : i < N) (hz : z < 2^d)
    (h : Index C B d N code (i+1) t m) :
    Chain C N (extend N code i C m) (entries N code i z) := by
  have ht : Chain C N (extend N code i C m) (entries N code (i+1) z) := by
    apply (h.chains z hz).move
    intro a ha _ b hb
    have hl := ((mem_entries hi).mp ha).1
    exact writeNode.outside _ (by unfold row;omega)
  rw [entries_step hi]
  split
  · rename_i he
    subst z
    refine ⟨hi,?_,?_,ht⟩
    · unfold extend writeNode
      rw [set_ne _ _ (by omega),set_same]
    · exact set_same ..
  · exact ht

theorem extend_run (r : Space D s C B d N) (hi : i < N)
    (a : Batch.Data D d N code label) (args : Batch.Args B d s i t m)
    (h : Index C B d N code (i+1) t m) (hc : m 17 = C)
    (h5 : m 5 = heads N code (i+1) (code i)) :
    tmp.Realizes D push m (extend N code i C m) 512 := by
  have hx := h.chains (code i) (a.keys i hi)
  have hn : (entries N code (i+1) (code i)).length < N :=
    (size _ _ _ _).trans_lt (by omega)
  exact push_run r.ok hc hi args.index (ptr_bound hx) h5 hn (length_at hx h.nil)

end Word3.Probe.Link
