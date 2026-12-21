import Word3.LinkAccount

/-! Right descriptor 24..31 and ticket descriptor 32..39. Word 19
accumulates the actual lengths. Every right match invokes the arithmetic
key program and then looks up the corresponding group once. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]

def countTicket := Code.seq (inspect 32 true) (.atom (.bin 19 .add 19 39))
def ticketTime (d : ℕ) := inspectTime d + 17

theorem ticket_run (h : Opened L D t m) (ha : L.a = 32) (fit : Fits D.limit m)
    (tab : Rows L xs c f item) (k : K) (key : m 38 = (c.value k:ℤ))
    (hv : m 19 = z) (w : z + (Radix.search c xs f k).count ≤ D.limit) :
    Achieves D countTicket m (ticketTime L.d) fun y =>
      y 19 = ((z+(Radix.search c xs f k).count:ℕ):ℤ) ∧ Fits D.limit y ∧
      ∀ j ≥ 18, j ≠ 19 → j ≠ 39 → y j = m j := by
  have hl := h.room.bounds
  have hkey : m (L.a+6) = (c.value k:ℤ) := by rw [ha];exact key
  obtain ⟨x,t₀,r₀,b,h5,_,safe,keep⟩ := inspect_run h fit hkey (tab.valid k) true
  rw [ha] at r₀ h5 keep
  have hval : x 39 = ((Radix.search c xs f k).count:ℤ) :=
    h5.trans (congrArg (fun n : ℕ => (n:ℤ)) (tab.count k))
  have h19 : x 19 = z := (keep _ (by decide) (by decide)).trans hv
  have eq : x 19 + x 39 = ((z + (Radix.search c xs f k).count:ℕ):ℤ) := by rw [h19,hval];omega
  have r₁ : Run D.input D.length D.words D.limit (.atom (.bin 19 .add 19 39)) x
      (Ram.set x 19 (x 19 + x 39)) 16 := by
    apply Run.atom (a:=.bin 19 .add 19 39)
    · simp only [Instr.access];omega
    · change (x 19+x 39).natAbs ≤ D.limit
      rw [eq,Int.natAbs_natCast];exact w
  exact ⟨_,_,r₀.seq r₁,by unfold ticketTime;omega,(set_same ..).trans eq,r₁.safe safe,
    fun j hj hj' hn => (set_ne _ _ hj').trans (keep j hj hn)⟩

def stores (P : Store → Prop) (v : ℕ) (m : Store) := P m ∧ m 19 = (v:ℤ)

def Quiet (P : Store → Prop) : Prop :=
  ∀ m n, P m → (∀ j ≥ 18, j ≠ 19 → j ≠ 31 → j ≠ 39 → n j = m j) → P n

theorem Quiet.stable {P : Store → Prop} (h : Quiet P) (v : ℕ) : Stable 24 (stores P v) := by
  intro m n hp he
  exact ⟨h m n hp.1 (fun i hi _ hn _ => he i hi hn),
    (he 19 (by decide) (by decide)).trans hp.2⟩

def keepsOuter (C N : ℕ) (m n : Store) :=
  n 31 = m 31 ∧ n 26 = m 26 ∧
  ∀ j, C ≤ j → j < C+2*(N+1) → n j = m j

def KeyFor (P : Store → Prop) (D : Device) (R L : Spec) (prep : Code)
    (price i word : ℕ) : Prop :=
  ∀ m, P m → Fits D.limit m → m 31 = ((i+1:ℕ):ℤ) → m 26 = R.C →
    Achieves D prep m price fun n => P n ∧ n 19 = m 19 ∧ n 38 = word ∧
      keepsOuter R.C R.N m n ∧ ∃ u, Opened L D u n

theorem count_step {P : Store → Prop} (hp : Quiet P) (hl : 40 ≤ R.C) (ha : L.a = 32)
    (tab : Rows L xs c f item) (k : K) {prep : Code} {fee : ℕ}
    (hk : KeyFor P D R L prep fee i (c.value k)) :
    Apply (stores P) id (cursor 24) (.seq prep countTicket) D R.C R.N i
      (fee+ticketTime L.d+1) (Radix.search c xs f k).count (Radix.search c xs f k).count := by
  intro z m fit h h31 h26 cap
  obtain ⟨n,t₀,r₀,c₀,hn,h19,h38,⟨ha1,ha2,hf⟩,u,ht⟩ := hk m h.1 fit h31 h26
  obtain ⟨y,t₁,r₁,c₁,hy,_,hkeep⟩ := ticket_run ht ha (r₀.safe fit) tab k h38 (h19.trans h.2) cap
  refine ⟨_,_,r₀.seq r₁,by omega,⟨hp _ _ hn (fun j hj h19 _ he => hkeep j hj h19 he),hy⟩,?_,?_,?_⟩
  · exact (hkeep 31 (by decide) (by decide) (by decide)).trans ha1
  · exact (hkeep 26 (by decide) (by decide) (by decide)).trans ha2
  · intro u hu hu'
    exact (hkeep u (by omega) (by omega) (by omega)).trans (hf u hu hu')

end Word3.Probe.Link
