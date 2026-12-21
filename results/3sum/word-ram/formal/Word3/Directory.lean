import Word3.Trie

namespace Word3.Trie
open Ram

variable {B p b q i : Nat} {t : Directory} {m n : Store}

theorem attach (h : Holds B t m) (hp : 0 < p) (ha : 0 < t.ptr p)
    (hb : b < 2) (missing : t.ptr (2*p+b) = 0) :
    Holds B (grow t p b hp) (create B t p b m) := by
  constructor
  · intro i hi
    rw [create_old (Nat.zero_le _) hi,link,set_ne _ _ (by unfold edge; omega)]
    exact h.null i hi
  · intro q hq i hi
    by_cases e : q = 2*p+b
    · have he : (grow t p b hp).ptr q = t.top+1 := by simp [grow,e]
      have hn := no_child h (by omega : 0 < 2*p+b) missing hi
      have hne : 2*q+i ≠ 2*p+b := by omega
      rw [he,create_new _ _ _ _ _ _ (by omega)]
      change 0 = ((if 2*q+i=2*p+b then t.top+1 else t.ptr (2*q+i) : Nat) : Int)
      rw [ite_eq_right hne,e,hn];rfl
    · have he : (grow t p b hp).ptr q = t.ptr q := by simp [grow,e]
      rw [he,create_old (t.bound q) (by omega),link]
      change Ram.set _ _ _ _ =
        ((if 2*q+i=2*p+b then t.top+1 else t.ptr (2*q+i) : Nat) : Int)
      by_cases child : 2*q+i=2*p+b
      · have qq : q=p := by omega
        have ii : i=b := by omega
        rw [ite_eq_left child,qq,ii,set_same]
      · have ne : edge B (t.ptr q) i ≠ edge B (t.ptr p) b := by
          intro hr
          unfold edge at hr
          have z := t.inject p q (by omega) ha
          omega
        rw [set_ne _ _ ne,ite_eq_right child,h.jump q hq i hi]

theorem preserve (h : Holds B t m) (hp : 0 < p)
    (hb : b < 2) (missing : t.ptr (2*p+b) = 0) (q : Nat) :
    content B (grow t p b hp) (create B t p b m) q = content B t m q := by
  by_cases e : q = 2*p+b
  · subst q
    rw [empty_content h missing,content,field,show (grow t p b hp).ptr (2*p+b) = t.top+1 by
        simp [grow],create_new _ _ _ _ _ _ (by decide)]
  · rw [content,field,show (grow t p b hp).ptr q = t.ptr q by simp [grow,e],
      create_old (t.bound q) (by decide),link,set_ne _ _ (by unfold edge;omega)]
    rfl

def region (B : Nat) (t : Directory) (m n : Store) :=
  ∀ i, B ≤ i → i < past B t.top → n i = m i

theorem region.edge_at (h : region B t m n) (q : Nat) (hi : i < 3) :
    n (edge B (t.ptr q) i) = m (edge B (t.ptr q) i) := by
  have := t.bound q
  exact h _ (by unfold edge; omega) (by unfold past edge;omega)

theorem Holds.of_region (h : Holds B t m) (g : region B t m n) : Holds B t n := by
  constructor
  · intro i hi
    exact (g _ (by unfold edge;omega) (by unfold past edge;omega)).trans (h.null _ hi)
  · intro q hq i hi
    exact (g.edge_at q (by omega : i < 3)).trans (h.jump q hq _ hi)

theorem region.data (h : region B t m n) (q : Nat) : content B t n q = content B t m q :=
  h.edge_at q (by decide : 2 < 3)

theorem update (h : Holds B t m) (hp : 0 < t.ptr p) (v : Int) :
    let n := Ram.set m (field B (t.ptr p)) v
    Holds B t n ∧ ∀ q, content B t n q = if p=q then v else content B t m q := by
  intro n
  constructor
  · constructor
    · intro i hi
      exact (set_ne _ _ (by unfold field edge;omega)).trans (h.null i hi)
    · intro q hq i hi
      exact (set_ne _ _ (by unfold field edge;omega)).trans (h.jump q hq i hi)
  · intro q
    by_cases e : p=q
    · subst q
      simp [content,n]
    · have hf : field B (t.ptr q) ≠ field B (t.ptr p) := by
        intro he
        unfold field edge at he
        exact e (t.inject p q (by omega) hp)
      rw [ite_eq_right e]
      exact set_ne m v hf

end Word3.Trie
