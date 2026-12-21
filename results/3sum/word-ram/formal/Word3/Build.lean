import Word3.BatchLoad

/-! All updates processed by a single clocked sweep. A new dictionary
does not scan or zero the address universe. -/
namespace Word3.Trie.Batch
open Ram
variable {D : Device} {B d N i s : Nat} {code : Nat → Nat} {val : Nat → Int}
  {m n : Store} {t u : Directory} {mode : Bool} {F : Nat → Nat → Int}

def circ (mode : Bool) := if mode then add else put
def one (mode : Bool) := Code.seq load (circ mode)
def build (mode : Bool) := Code.seq setup (tmp.down 6 (.reg 6) (one mode))
def span (B N d : Nat) := past B (1+N*d)
def Frame (B N d : Nat) (m n : Store) :=
  ∀ j ≥ 7, j < B ∨ span B N d ≤ j → n j = m j
def price (N d : Nat) := 677+(1251+1989*d)*N
def modify (mode : Bool) (old v : Int) := if mode then old+v else v

structure Goal (mode : Bool) (D : Device) (d N : Nat)
    (code : Nat → Nat) (val : Nat → Int) (F : Nat → Nat → Int) : Prop where
  initial : ∀ z, F N z = 0
  fits : ∀ i ≤ N, ∀ z < 2^d, (F i z).natAbs ≤ D.limit
  exact : ∀ i < N, ∀ z, F i z =
    if code i = z then modify mode (F (i+1) z) (val i) else F (i+1) z

structure Valid (m : Store) (B d s N : Nat) (F : Nat → Nat → Int)
    (i : Nat) (t : Directory) (n : Store) : Prop where
  args : Args B d s i t n
  tree : Holds B t n
  space : t.top+i*d ≤ 1+N*d
  data : ∀ z < 2^d, value B d t n z = F i z
  frame : Frame B N d m n

theorem one_ok (r : Room D s B d N) (a : Data D d N code val)
    (spec : Goal mode D d N code val F) (init : Installed n s N code val)
    (hi : i < N) (h : Args B d s i t n) (ht : Holds B t n) (space : t.top+d ≤ 1+N*d)
    (hv : ∀ z < 2^d, value B d t n z = F (i+1) z) :
    tmp.Ends D (one mode) n (1163+1989*d) fun y =>
      ∃ u, Args B d s i u y ∧ Holds B u y ∧ u.top ≤ t.top+d ∧
        (∀ z < 2^d, value B d u y z = F i z) ∧ Frame B N d n y := by
  have low := r.starts
  have hb := r.separate
  obtain ⟨b,r₁,x,w,v,hb',k⟩ := load_one r a init hi h
  have reg : region B t n b := fun j hj _ => k j (.inr (by omega))
  have req : Request D B t (code i) d b :=
    ⟨r.space.widen space,ht.of_region reg,hb'.base,hb'.last,x,w,a.codes i hi,a.keys i hi⟩
  have hh (z : Nat) (hz : z < 2^d) : value B d t b z = F (i+1) z :=
    (reg.data _).trans (hv z hz)
  have small : (b 5).natAbs ≤ D.limit := by rw [v];exact a.values _ hi
  have new : tmp.Ends D (circ mode) b (640+1989*d) fun y =>
      ∃ u, Changed B d (code i) t b (modify mode (F (i+1) (code i)) (val i)) u y := by
    cases mode with
    | false =>
      have g := (assign req small).le (show 420+1989*d ≤ 640+1989*d by omega)
      simpa only [circ,modify,v,Bool.false_eq_true,↓reduceIte] using g
    | true =>
      have old := hh _ (a.keys i hi)
      have sum := spec.fits i (Nat.le_of_lt hi) (code i) (a.keys i hi)
      rw [spec.exact _ hi,ite_eq_left rfl] at sum
      have g := accumulate req small
        (by rw [old];exact spec.fits _ hi (code i) (a.keys i hi))
        (by rw [v,old];exact sum)
      simpa only [circ,modify,v,old,↓reduceIte] using g
  obtain ⟨y,r₂,u,g⟩ := new
  have other (j : Nat) (hj : 6 ≤ j) (ho : j < B ∨ span B N d ≤ j) : y j = n j := by
    have z : Private B (t.top+d) j := by unfold Private past edge;unfold span past edge at ho;omega
    exact (g.outer j z).trans (k _ (.inr hj))
  have hh6 := other 6 (by decide) (.inl (by omega))
  have hh7 := other 7 (by decide) (.inl (by omega))
  have hh16 := other 16 (by decide) (.inl (by omega))
  rw [one,show 1163+1989*d=522+(640+1989*d)+1 by omega]
  refine (r₁.seq r₂).ends ⟨u,⟨g.base,g.top,hh6.trans h.index,hh7.trans h.first,
    hh16.trans h.depth⟩,g.valid,g.cap,?_,fun j hj => other j (by omega)⟩
  intro z hz
  rw [g.update _ hz,hh _ hz,spec.exact i hi z]
  split
  · rename_i e
    rw [e]
  · rfl

structure Built (B d s N : Nat) (F : Nat → Int) (m n : Store) (t : Directory) : Prop where
  base : n 0 = B
  top : n 1 = t.top
  depth : n 16 = d
  valid : Holds B t n
  size : t.top ≤ 1+N*d
  data : ∀ z < 2^d, value B d t n z = F z
  keep : ∀ j ≥ 16, j < B ∨ span B N d ≤ j → n j = m j
  src : n 7 = s

theorem build_run (r : Room D s B d N) (a : Data D d N code val)
    (spec : Goal mode D d N code val F) (records : Installed m s N code val)
    (base : m 0 = B) (count : m 6 = N) (src : m 7 = s) (depth : m 16 = d) :
    Achieves D (build mode) m (price N d)
       fun y => ∃ u, Built B d s N (F 0) m y u := by
  have ha := r.starts
  have hb := r.separate
  obtain ⟨hc,hd,he⟩ := r.high
  obtain ⟨y,r₀,base',top',ok,zero,fx⟩ :=
    setup_ok base (r.space.widen (by omega : 1 ≤ 1+N*d))
  have hi : y 6 = N := (fx 6 (by decide) (.inl (by omega))).trans count
  have hbound : Term.Ready D y 8 16 (.reg 6) :=
    ⟨by omega,.inl (by decide),by rw [hi,Int.natAbs_natCast];omega⟩
  let Inv (i : Nat) (n : Store) := ∃ t, Valid m B d s N F i t n
  have start : Inv N (Ram.set y 6 N) := by
    have rg : region B Trie.init y (Ram.set y 6 N) :=
      fun _ hj _ => set_ne _ _ (by omega)
    have hold : ∀ j ≥ 7, j < B ∨ span B N d ≤ j → Ram.set y 6 N j = m j := by
      intro j hj h
      unfold span past edge at h
      exact (set_ne _ _ (by omega)).trans (fx _ (by omega) (by omega))
    refine ⟨Trie.init,⟨(set_ne _ _ (by decide : 0≠6)).trans base',
      (set_ne _ _ (by decide : 1≠6)).trans top',set_same ..,
      (hold 7 (by decide) (.inl (by omega))).trans src,
      (hold 16 (by decide) (.inl (by omega))).trans depth⟩,ok.of_region rg,Nat.le_refl _,
      fun z _ => ?_,hold⟩
    unfold value
    rw [rg.data,zero,spec.initial]
  have step : ∀ i < N, ∀ n, Inv (i+1) n →
      tmp.Ends D (one mode) (Ram.set n 6 (i:Int)) (1163+1989*d) (Inv i) := by
    rintro i hi n ⟨t,h⟩
    let q := Ram.set n 6 (i:Int)
    have keep (j : Nat) (hj : 7 ≤ j) (hj' : j < B ∨ span B N d ≤ j) :
        q j = m j := (set_ne _ _ (by omega)).trans (h.frame _ hj hj')
    have rg : region B t n q := fun _ hj _ => set_ne _ _ (by omega)
    have q0 : Args B d s i t q :=
      ⟨(set_ne _ _ (by decide : 0≠6)).trans h.args.base,
       (set_ne _ _ (by decide : 1≠6)).trans h.args.last,set_same ..,
       (keep 7 (by decide) (.inl (by omega))).trans src,
       (keep 16 (by decide) (.inl (by omega))).trans depth⟩
    have installed : Installed q s N code val := by
      intro j hj
      rw [keep _ (by omega) (.inl (by omega)),keep _ (by omega) (.inl (by omega))]
      exact records _ hj
    have hh := h.space
    rw [Nat.succ_mul] at hh
    apply (one_ok r a spec installed hi q0 (h.tree.of_region rg) (by omega)
      (fun _ hz => (rg.data _).trans (h.data _ hz))).imp
    rintro z ⟨u,hA,hT,hU,hF,hV⟩
    exact ⟨u,hA,hT,by omega,hF,fun j hj h0 => (hV j hj h0).trans (keep j hj h0)⟩
  have run := tmp.down_ok (j:=N) (i:=6) (by omega) (.inl (by decide))
    (by simp [tmp,Temp.span];omega) hbound (by simp [tmp,Temp.span,Term.height];omega)
    hi start (by rintro _ _ ⟨_,h⟩;exact h.args.index) step
  obtain ⟨z,rz,u,hz⟩ := run
  have act := (r₀.seq rz).le (u:=price N d)
    (by simp [price,Temp.downTime,Term.charge,show 1163+1989*d+88=1251+1989*d by omega];omega)
  apply act.exec.imp
  intro out ho
  have rg : region B u z out := fun _ hj _ => ho _ (.inr (by unfold tmp;dsimp;omega))
  have cap := hz.space
  rw [Nat.zero_mul,Nat.add_zero] at cap
  refine ⟨u,(ho 0 (.inl (by decide))).trans hz.args.base,
    (ho 1 (.inl (by decide))).trans hz.args.last,
    (ho 16 (.inr (by decide))).trans hz.args.depth,hz.tree.of_region rg,cap,
    fun _ h => (rg.data _).trans (hz.data _ h),
    fun j hj h => (ho _ (.inr hj)).trans (hz.frame j (by omega) h),
    (ho 7 (.inl (by decide))).trans hz.args.first⟩

end Word3.Trie.Batch
