import Word3.LinkRead

/-! One descending insertion adds the source occurrence even if the
stored key has already appeared. No key lookup uses a table-sized scan. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def insert := Code.seq read (.seq push (Batch.one false))
def insertionTime (d : ℕ) := 2600 + 3978*d

theorem insert_run (r : Space D s C B d N) (hi : i < N)
    (a : Batch.Data D d N code label) (rec : Batch.Installed m s N code label)
    (args : Batch.Args B d s i t m) (h : Index C B d N code (i+1) t m) (hc : m 17 = C) :
    tmp.Ends D insert m (insertionTime d) (Live C B d s N code m i) := by
  have hs := r.start
  have hv := r.records
  have hb := r.slots
  obtain ⟨y,rr,head_old,ay,fr⟩ := read_run r hi a rec args h
  have hy := h.from r.lower (fun j hj => fr _ (by omega))
  have cy : y 17 = C := (fr 17 (by decide)).trans hc
  have rw' := extend_run r hi a ay hy cy head_old
  let w := extend N code i C y
  have eq (j : ℕ) (hj : j < C ∨ C+2*(N+1) ≤ j) : w j = y j :=
    extend_other _ _ hj hi
  have fw : Frame C B d N m w :=
    fun j hj => (eq j hj.2.1).trans (fr j (by have := hj.1; omega))
  have aw : Batch.Args B d s i t w := by
    have hold (j : ℕ) (hj : j ≤ 17) := eq j (.inl (by omega))
    exact ⟨(hold 0 (by decide)).trans ay.base,(hold 1 (by decide)).trans ay.last,
      (hold 6 (by decide)).trans ay.index,(hold 7 (by decide)).trans ay.first,
      (hold 16 (by decide)).trans ay.depth⟩
  have reg : region B t y w := fun j hj _ => eq j (.inr (by omega))
  have ht := hy.cap
  rw [Nat.succ_mul] at ht
  obtain ⟨n,rn,u,an,tree,cap,data,keep⟩ := Batch.one_ok r.tree a
    (heads_goal r.ok.bound d code) (fw.source r rec) hi aw (hy.valid.of_region reg) (by omega)
    (fun z hz => (reg.data (key d z)).trans (hy.data _ hz))
  have hn : Index C B d N code i u n := by
    have ho (j : ℕ) (h1 : C ≤ j) (h2 : j < C+2*(N+1)) : n j = w j :=
      keep _ (by omega) (.inl (by omega))
    exact ⟨tree,by omega,data,(ho C le_rfl (by omega)).trans
      ((extend_zero _).trans hy.nil),fun z hz => (extend_chains hi hz hy).frame ho⟩
  have cn : n 17 = C :=
    (keep 17 (by decide) (.inl (by omega))).trans ((eq 17 (.inl (by omega))).trans cy)
  have fn : Frame C B d N w n :=
    fun j hj => keep j (Nat.le_trans (by decide : 7 ≤ 18) hj.1) hj.2.2
  exact ((rr.seq (rw'.seq rn)).le (by unfold insertionTime; omega)).ends
    ⟨⟨u,hn,an⟩,cn,fw.trans fn⟩

theorem iter_run (r : Space D s C B d N) (hi : i < N)
    (a : Batch.Data D d N code label) (rec : Batch.Installed m s N code label)
    (h : Live C B d s N code m (i+1) n) :
    tmp.Ends D insert (Ram.set n 6 i) (insertionTime d) (Live C B d s N code m i) := by
  obtain ⟨t,hx,ar⟩ := h.desc
  have hs := r.ok.start
  let w := Ram.set n 6 (i:ℤ)
  have hw : Index C B d N code (i+1) t w :=
    hx.from r.lower (fun j hj => set_ne _ _ (by omega))
  have aw : Batch.Args B d s i t w :=
    ⟨(set_ne _ _ (by decide : 0 ≠ 6)).trans ar.base,
     (set_ne _ _ (by decide : 1 ≠ 6)).trans ar.last,set_same ..,
     (set_ne _ _ (by decide : 7 ≠ 6)).trans ar.first,
     (set_ne _ _ (by decide : 16 ≠ 6)).trans ar.depth⟩
  have fw : Frame C B d N m w := h.frame.trans fun j hj =>
    set_ne _ _ (by have := hj.1;omega)
  have cw : w 17 = C := (set_ne _ _ (by decide : 17 ≠ 6)).trans h.links
  exact (insert_run r hi a (fw.source r rec) aw hw cw).imp
    (fun _ h' => ⟨h'.desc,h'.links,fw.trans h'.frame⟩)

end Word3.Probe.Link
