import Word3.LinkSpace

/-! Computing the descriptor offsets on the RAM itself. Inputs are
the right source address, both row counts and both key widths. Every
other pointer follows by short additions and multiplications. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def chainAt (a : ℕ) := Term.op .add (.reg a) (.op .mul (num 2) (.reg (a+1)))
def treeAt (a : ℕ) := Term.op .add (.reg (a+2))
  (.op .mul (num 2) (.op .add (.reg (a+1)) (num 1)))
def layoutAt (a : ℕ) := Code.seq (tmp.assign (a+2) (chainAt a)) (tmp.assign (a+3) (treeAt a))

def secondAt := Term.op .add (.reg 27) (.op .add (num 6)
  (.op .mul (num 3) (.op .mul (.op .add (.reg 25) (num 1)) (.reg 28))))

def createBoth := Code.seq (layoutAt 24)
  (.seq (tmp.assign 32 secondAt) (layoutAt 32))

structure Sizes (R T : Spec) (m : Store) : Prop where
  start : m 24 = R.s
  right : m 25 = R.N
  widthR : m 28 = R.d
  left : m 33 = T.N
  widthT : m 36 = T.d

variable {q : Spec}

theorem layout_run (v : Valid q D) (h : compact q)
    (hs : m q.a = q.s) (hn : m (q.a+1) = q.N) (hd : m (q.a+4)=q.d) :
    Achieves D (layoutAt q.a) m 300 fun n =>
      Inputs q n ∧ ∀ j ≥ 16, j ≠ q.a+2 → j ≠ q.a+3 → n j=m j := by
  have hv := v.bounds
  have hc := h.1
  have hb := h.2
  have ht : Good D m (chainAt q.a) q.C := by
    simp [Good,chainAt,Term.Ready,Term.External,Term.val,num,Op.eval,hs,hn,hc]
    omega
  let x := Ram.set m (q.a+2) (q.C:ℤ)
  have hx : x (q.a+2) = q.C := set_same ..
  have hy : x (q.a+1) = q.N := (set_ne _ _ (by omega : q.a+1 ≠ q.a+2)).trans hn
  have htree : Good D x (treeAt q.a) q.B := by
    simp [Good,treeAt,Term.Ready,Term.External,Term.val,num,Op.eval,hx,hy,hb]
    omega
  have u := ht.move (by omega : q.a+2 < D.words)
    (by simp [tmp,Temp.span,Term.height,chainAt,num];omega)
  have w := htree.move (by omega : q.a+3 < D.words)
    (by simp [tmp,Temp.span,Term.height,treeAt,num];omega)
  obtain ⟨y,t,r,le,keep⟩ := (u.seq w).exec
  have e (j : ℕ) (hj : 16 ≤ j) (h1 : j ≠ q.a+2) (h2 : j ≠ q.a+3) : y j=m j :=
    (keep _ (.inr hj)).trans ((set_ne _ _ h2).trans (set_ne _ _ h1))
  refine ⟨_,_,r,?_,⟨(e _ (by omega) (by omega) (by omega)).trans hs,
    (e _ (by omega) (by omega) (by omega)).trans hn,?_,?_,
    (e _ (by omega) (by omega) (by omega)).trans hd⟩,e⟩
  · simp [Term.charge,chainAt,treeAt,num] at le
    omega
  · exact (keep _ (.inr (by change 16 ≤ _;omega))).trans
      ((set_ne _ _ (by omega : q.a+2 ≠ q.a+3)).trans hx)
  · exact (keep _ (.inr (by change 16 ≤ _;omega))).trans (set_same ..)

theorem layout_next (v : Valid R D) (ha : R.a=24) (h : Inputs R m) :
    Achieves D (tmp.assign 32 secondAt) m 280 fun n =>
      n 32 = R.stop ∧ ∀ j ≥ 16, j ≠ 32 → n j=m j := by
  have := v.bounds
  have hr : m 27 = R.B := by simpa only [ha] using h.root
  have hn : m 25 = R.N := by simpa only [ha] using h.count
  have hd : m 28 = R.d := by simpa only [ha] using h.depth
  have hw := v.extra
  have hu := v.region.tree.short
  have he : R.stop = R.B + (6+3*((R.N+1)*R.d)) := by
    unfold Spec.stop endAt past edge;ring
  rw [he] at hw
  have ht : Good D m secondAt R.stop := by
    simp [Good,secondAt,Term.Ready,Term.External,Term.val,num,Op.eval,hr,hn,hd,he]
    have hcast : (((R.N+1):ℕ):ℤ) * R.d = ((R.N:ℤ)+1)*R.d := by push_cast; rfl
    omega
  obtain ⟨x,t,r,c,e⟩ := (ht.move (by omega : 32 < D.words)
    (by simp [tmp,Temp.span,Term.height,secondAt,num];omega)).exec
  exact ⟨_,_,r,by simp [Term.charge,secondAt,num] at c;omega,
    (e _ (.inr (by decide))).trans (set_same ..),
    fun _ hj ht => (e _ (.inr hj)).trans (set_ne _ _ ht)⟩

theorem descriptors (h : Setup D f R T) (e : tight R T)
    (sz : Sizes R T m) (fit : Fits D.limit m) :
    Achieves D createBoth m 882 fun n =>
      Inputs R n ∧ Inputs T n ∧ Fits D.limit n ∧ (∀ j ≥ 40, n j=m j) ∧
      n 19=m 19 ∧ n 20=m 20 := by
  have hr := h.right
  have ht := h.left
  obtain ⟨x,t₁,r₁,c₁,q,hx⟩ := layout_run h.roomR e.1
    (by rw [hr];exact sz.start) (by rw [hr];exact sz.right) (by rw [hr];exact sz.widthR)
  obtain ⟨y,t₂,r₂,c₂,q',hy⟩ := layout_next h.roomR hr q
  have step (j : ℕ) (hj : 33 ≤ j) : y j=m j :=
    (hy _ (by omega) (by omega)).trans (hx _ (by omega) (by omega) (by omega))
  have hs : y T.a = T.s := by rw [ht,e.2.2]; exact q'
  have hn : y (T.a+1) = T.N := by rw [ht]; exact (step _ (by decide)).trans sz.left
  have hd : y (T.a+4) = T.d := by rw [ht]; exact (step _ (by decide)).trans sz.widthT
  obtain ⟨z,t₃,r₃,c₃,q'',hz⟩ := layout_run h.roomT e.2.1 hs hn hd
  have low (j : ℕ) (hl : 16 ≤ j) (hj : j < 32) : z j=x j :=
    (hz _ hl (by omega) (by omega)).trans (hy _ hl (by omega))
  rw [hr] at r₁
  rw [ht] at r₃
  refine ⟨_,_,r₁.seq (r₂.seq r₃),by omega,?_,q'',r₃.safe (r₂.safe (r₁.safe fit)),
    fun _ _ => (hz _ (by omega) (by omega) (by omega)).trans (step _ (by omega)),
    (low _ (by decide) (by decide)).trans (hx _ (by decide) (by omega) (by omega)),
    (low _ (by decide) (by decide)).trans (hx _ (by decide) (by omega) (by omega))⟩
  exact ⟨(low _ (by omega) (by omega)).trans q.source,(low _ (by omega) (by omega)).trans q.count,
    (low _ (by omega) (by omega)).trans q.link,(low _ (by omega) (by omega)).trans q.root,
    (low _ (by omega) (by omega)).trans q.depth⟩

def enter (body : Code) := Code.seq createBoth body

theorem enter_run (h : Setup D f R T) (e : tight R T) (loc : Local f R.s T.stop P)
    (sz : Sizes R T m) (fit : Fits D.limit m) (hp : P m)
    {body : Code} {a : ℕ} {Q : Store → Prop}
    (op : ∀ x, Loaded P R T x → Fits D.limit x → (∀ j ≥ f, x j=m j) →
      x 19=m 19 → x 20=m 20 → Achieves D body x a Q) :
    Achieves D (enter body) m (a+883) Q := by
  obtain ⟨x,t,r,c,hr,ht,fx,hx,h19,h20⟩ := descriptors h e sz fit
  have he (j : ℕ) (hj : f ≤ j) := hx j (by have := h.low;omega)
  obtain ⟨y,u,s,b,q⟩ := op x ⟨loc _ _ hp (fun _ hj _ => he _ hj),hr,ht⟩ fx he h19 h20
  exact ⟨_,_,r.seq s,by omega,q⟩

end Word3.Probe.Link
