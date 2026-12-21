import Word3.LinkInsert

/-!
One finite RAM program constructs all heads, next links and lengths.
The initial values of the trie interval and link slots are arbitrary.
-/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

structure Header (B C d s N : ℕ) (m : Store) : Prop where
  base : m 0 = B
  count : m 6 = N
  src : m 7 = s
  depth : m 16 = d
  links : m 17 = C

def start := Code.seq Trie.setup (tmp.store (.reg 17) (num 0))
def build := Code.seq start (tmp.down 6 (.reg 6) insert)
def price (d N : ℕ) := 800 + (2688+3978*d)*N

theorem start_run (r : Space D s C B d N) (h : Header B C d s N m) (code : ℕ → ℕ) :
    tmp.Ends D start m 700 (Live C B d s N code m N) := by
  have hs := r.start
  have hc := r.records
  have hb := r.slots
  obtain ⟨hw,_,hl⟩ := r.tree.high
  obtain ⟨v,rv,h0,h1,hv,hz,ho⟩ :=
    setup_ok h.base (r.tree.space.widen (by omega : 1 ≤ 1+N*d))
  have h17 : v 17 = C := (ho 17 (by decide) (.inl (by omega))).trans h.links
  have ha : Good D v (.reg 17) C := by
    simp [Good,Term.Ready,Term.val,Term.External,h17]
    omega
  have hr : Good D v (num 0) 0 := ⟨Nat.zero_le _,rfl⟩
  have rp := ha.put hr (by omega) (by simp [Temp.span,tmp,Term.height,num];omega)
  let w := Ram.set v C 0
  have reg : region B Trie.init v w := fun i hi _ => set_ne _ _ (by omega)
  have hi : Index C B d N code N Trie.init w := by
    refine ⟨hv.of_region reg,Nat.le_refl _,?_,set_same ..,?_⟩
    · intro x _
      rw [value,reg.data,hz]
      simp [heads,head]
    · intro x _
      rw [entries_end]
      exact trivial
  have outside (j : ℕ) (hj : 2 ≤ j) (hj' : j < C ∨ C+2*(N+1) ≤ j)
      (hj'' : j < B ∨ Batch.span B N d ≤ j) : w j = m j :=
    (set_ne _ _ (by omega : j ≠ C)).trans (ho j hj
      (by unfold Batch.span past edge at hj'';omega))
  have low (j : ℕ) (hj : 2 ≤ j) (he : j ≤ 17) := outside j hj (.inl (by omega)) (.inl (by omega))
  have ar : Batch.Args B d s N Trie.init w :=
    ⟨(set_ne _ _ (by omega : 0 ≠ C)).trans h0, (set_ne _ _ (by omega : 1 ≠ C)).trans h1,
      (low 6 (by decide) (by decide)).trans h.count,(low 7 (by decide) (by decide)).trans h.src,
      (low 16 (by decide) (by decide)).trans h.depth⟩
  apply ((rv.seq rp).le (by simp [num,Term.charge] : _ ≤ 700)).ends
  exact ⟨⟨_,hi,ar⟩,(low 17 (by decide) (by decide)).trans h.links,
    fun j hj => outside _ (by have := hj.1;omega) hj.2.1 hj.2.2⟩

theorem Live.reuse {p : Store} (h : Live C B d s N code m i n) (hc : 18 ≤ C) (hb : C ≤ B)
    (he : ∀ j, j < 8 ∨ 16 ≤ j → p j = n j) :
    Live C B d s N code m i p := by
  obtain ⟨t,h1,h2⟩ := h.desc
  have hi := h1.from hb (fun j hj => he j (.inr (by omega)))
  have ha : Batch.Args B d s i t p :=
    ⟨(he _ (.inl (by decide))).trans h2.base,(he _ (.inl (by decide))).trans h2.last,
      (he _ (.inl (by decide))).trans h2.index,(he _ (.inl (by decide))).trans h2.first,
      (he _ (.inr (by decide))).trans h2.depth⟩
  exact ⟨⟨_,hi,ha⟩,(he _ (.inr (by decide))).trans h.links,h.frame.trans
    (fun j hj => he j (.inr (by have := hj.1;omega)))⟩

theorem build_end (r : Space D s C B d N) (h : Header B C d s N m)
    (a : Batch.Data D d N code label) (rec : Batch.Installed m s N code label) :
    tmp.Ends D build m (price d N) (Live C B d s N code m 0) := by
  obtain ⟨y,ry,hy⟩ := start_run r h code
  obtain ⟨t,_,h1⟩ := hy.desc
  have hs := r.ok.start
  have hc := r.ok.stop
  have hn := r.ok.bound
  have h6 : Term.Ready D y 8 16 (.reg 6) :=
    ⟨by omega,.inl (by decide),by rw [h1.index,Int.natAbs_natCast];exact hn⟩
  have inv : Live C B d s N code m N (Ram.set y 6 N) := by
    rw [show Ram.set y 6 N = y by
      funext j
      by_cases he : j=6
      · subst j;rw [set_same,h1.index]
      · exact set_ne _ _ he]
    exact hy
  have run := tmp.down_ok (i:=6) (j:=N) (t:=insertionTime d)
    (Inv:=Live C B d s N code m) (a:=insert) (by omega) (.inl (by decide))
    (by simp [tmp,Temp.span];omega) h6 (by simp [tmp,Temp.span,Term.height];omega)
    h1.index inv (by rintro _ _ ⟨⟨_,_,ha⟩,_,_⟩;exact ha.index)
    (fun _ hi _ hi' => iter_run r hi a rec hi')
  exact ⟨run.choose,(ry.seq run.choose_spec.1).le (by
    simp [price,Temp.downTime,Term.charge,insertionTime,
      show 2600+3978*d+88=2688+3978*d by omega];omega),run.choose_spec.2⟩

theorem build_run (r : Space D s C B d N) (h : Header B C d s N m)
    (a : Batch.Data D d N code label) (rec : Batch.Installed m s N code label) :
    Achieves D build m (price d N) (Live C B d s N code m 0) := by
  apply (build_end r h a rec).exec.imp
  rintro y ⟨v,hv,he⟩
  exact hv.reuse r.ok.start r.lower he

end Word3.Probe.Link
