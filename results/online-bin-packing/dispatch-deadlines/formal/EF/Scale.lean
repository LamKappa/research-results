import EF.Play
import EF.Invariants
import OBP.FF

/-! A scale u is protected if no two bins present at the same time both
contain an item of size at most u and retain room for u. -/
namespace OBP.EF

def Scale (u : ℝ) : Prop := u = 2/9 ∨ u = 5/18 ∨ u = 1/3
def Small (u : ℝ) (b : Bin) : Prop := ∃ x ∈ b, x.s ≤ u
def Thin (u : ℝ) (b : Bin) : Prop := Small u b ∧ vol b + u ≤ 1

def Safe (b c : Bin) : Prop :=
  1 < vol b + vol c ∧ ∀ u, Scale u → Thin u b → Thin u c → False

def AtCut (R : Bin → Bin → Prop) (b c : Bin) : Prop :=
  ∀ t, Here b t → Here c t → R (FF.through b t) (FF.through c t)

def Protected (A : Online) : Prop := ∀ xs, Valid xs → (A.run xs).Pairwise (AtCut Safe)

def Micro (θ : ℝ) : Choice := fun x _ _ q =>
  x.s ≤ θ → ∀ c ∈ q, ¬Can c x

theorem Safe.symm {b c : Bin} (h : Safe b c) : Safe c b :=
  ⟨by rw [add_comm]; exact h.1,fun u hu hc hb => h.2 u hu hb hc⟩

/-- For a fixed scale, either the age priority or the existing-small-item
priority suffices. The first invariant also records which bin is older. -/
def Prior (f : Choice) (u : ℝ) (age : Prop) : Prop :=
  ∀ x p b q, f x p b q → x.s ≤ u →
    (age → ∀ c ∈ q, ¬Can c x) ∧
    (¬age → ∀ c ∈ p ++ b :: q, Can c x → Small u c → Small u b)

def Link (u : ℝ) (age : Prop) (b c : Bin) : Prop :=
  1 < vol b + vol c ∧
  (Small u b → vol c + u ≤ 1 → (age ∨ (vol b + u ≤ 1 ∧ Small u c)) → False)

theorem Small.old {u : ℝ} {x : Item} {b : Bin} (h : Small u (x ::ₘ b)) :
    x.s ≤ u ∨ Small u b := by
  obtain ⟨z,hz,hs⟩ := h
  rcases Multiset.mem_cons.mp hz with rfl|hz
  · exact .inl hs
  exact .inr ⟨z,hz,hs⟩

theorem through_all {b : Bin} {t : ℝ} (h : ∀ x ∈ b, x.a ≤ t) : FF.through b t = b :=
  Multiset.filter_eq_self.mpr h

theorem through_old {b : Bin} {x : Item} {t : ℝ} (h : ¬x.a ≤ t) :
    FF.through (x ::ₘ b) t = FF.through b t := Multiset.filter_cons_of_neg _ h

theorem through_new {b : Bin} {x : Item} {t : ℝ} (h : x.a ≤ t) :
    FF.through (x ::ₘ b) t = x ::ₘ FF.through b t := Multiset.filter_cons_of_pos _ h

theorem Can.of_room {c : Bin} {u : ℝ} {x : Item} {t : ℝ} (ht : Here c t)
    (hx : x.a ≤ t) (hs : x.s ≤ u) (hv : vol c + u ≤ 1) : Can c x :=
  ⟨by linarith,fun y hy => hx.trans (ht.2 y hy)⟩

theorem open_link {u : ℝ} {age : Prop} {x : Item} {c : Bin}
    (past : ∀ y ∈ c, y.a ≤ x.a) (no : ¬Can c x) :
    AtCut (Link u age) {x} c := by
  intro t hx hc
  have ht : x.a ≤ t := by simpa using hx.1
  rw [through_all (by simpa),through_all (fun y hy => (past y hy).trans ht)]
  refine ⟨?_,?_⟩
  · rw [vol_singleton,add_comm]
    exact lt_of_not_ge (fun h => no (Can.of_room hc ht le_rfl h))
  intro hs hv _
  have he : x.s ≤ u := by simpa [Small] using hs
  exact no (Can.of_room hc ht he hv)

variable {u : ℝ} {age : Prop} {b c : Bin} {x : Item}

theorem left_link (old : AtCut (Link u age) b c)
    (hb : ∃ y ∈ b, y.a ≤ x.a) (pc : ∀ y ∈ c, y.a ≤ x.a)
    (pb : ∀ y ∈ b, y.a ≤ x.a) (pos : 0 < x.s)
    (pref : x.s ≤ u → Can c x → ¬age ∧ (Small u c → Small u b)) :
    AtCut (Link u age) (x ::ₘ b) c := by
  intro t ht hc
  have h := old t (ht.old hb) hc
  by_cases hx : x.a ≤ t
  · have eb := through_all (b:=b) (fun y hy => (pb y hy).trans hx)
    have ec := through_all (b:=c) (fun y hy => (pc y hy).trans hx)
    rw [eb,ec] at h
    rw [through_new hx,eb,ec]
    refine ⟨by rw [vol_cons]; linarith [h.1],?_⟩
    intro sm hv g
    have g' : age ∨ (vol b + u ≤ 1 ∧ Small u c) := g.imp_right (fun hh =>
      ⟨by have s := hh.1; rw [vol_cons] at s; linarith,hh.2⟩)
    apply h.2 _ hv g'
    rcases sm.old with hs|hs
    · obtain ⟨hn,imp⟩ := pref hs (Can.of_room hc hx hs hv)
      exact imp (g'.resolve_left hn).2
    exact hs
  rwa [through_old hx]

theorem right_link (old : AtCut (Link u age) c b)
    (hb : ∃ y ∈ b, y.a ≤ x.a) (pc : ∀ y ∈ c, y.a ≤ x.a)
    (pb : ∀ y ∈ b, y.a ≤ x.a) (pos : 0 < x.s)
    (pref : x.s ≤ u → Can c x → ¬age → Small u c → Small u b) :
    AtCut (Link u age) c (x ::ₘ b) := by
  intro t hc ht
  have h := old t hc (ht.old hb)
  by_cases hx : x.a ≤ t
  · have eb := through_all (b:=b) (fun y hy => (pb y hy).trans hx)
    have ec := through_all (b:=c) (fun y hy => (pc y hy).trans hx)
    rw [eb,ec] at h
    rw [through_new hx,eb,ec]
    refine ⟨by rw [vol_cons]; linarith [h.1],?_⟩
    intro sm hv g
    rw [vol_cons] at hv
    apply h.2 sm (by linarith)
    by_cases hg : age
    · exact Or.inl hg
    obtain ⟨hs,hm⟩ := g.resolve_left hg
    right
    exact ⟨hs,hm.old.elim (fun he => pref he (Can.of_room hc hx he hs) hg sm) id⟩
  rwa [through_old hx]


theorem update_link {f : Choice} (order : Prior f u age) {l r}
    (move : Takes f x l r) (pos : 0 < x.s) (hn : ∀ b ∈ l, b ≠ 0)
    (past : ∀ b ∈ l, ∀ y ∈ b, y.a ≤ x.a) (prev : l.Pairwise (AtCut (Link u age))) :
    r.Pairwise (AtCut (Link u age)) := by
  cases move with
  | fresh _ h => exact List.pairwise_cons.mpr ⟨fun c hc => open_link (past _ hc) (h c hc),prev⟩
  | reuse p b q _ he =>
    have mb : b ∈ p ++ b :: q := by simp
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero (hn _ mb)
    have hb : ∃ z ∈ b, z.a ≤ x.a := ⟨y,hy,past b mb y hy⟩
    obtain ⟨hl,hr,hcross⟩ := List.pairwise_append.mp prev
    obtain ⟨hq,tail⟩ := List.pairwise_cons.mp hr
    refine List.pairwise_append.mpr ⟨hl,List.pairwise_cons.mpr ⟨?_,tail⟩,?_⟩
    · intro c hc
      have mc : c ∈ p ++ b :: q := by simp [hc]
      apply left_link (hq _ hc) hb (past _ mc) (past _ mb) pos
      intro hs can
      have guard := order x p b q he hs
      have na : ¬age := fun ha => guard.1 ha c hc can
      exact ⟨na,guard.2 na c mc can⟩
    intro c hc z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have mc : c ∈ p ++ b :: q := by simp [hc]
      apply right_link (hcross _ hc _ (by simp)) hb (past _ mc) (past _ mb) pos
      exact fun hs can na => (order x p b q he hs).2 na c mc can
    exact hcross _ hc _ (by simp [hz])

theorem link_history {A : Online} {f : Choice} (hA : Obeys A f)
    (order : Prior f u age) {xs : List Item} (hv : Valid xs) :
    (A.run xs).Pairwise (AtCut (Link u age)) := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    apply update_link order (hA x xs hv) hv.2.2.2.1
      (fun b hb => (A.good hv.1 _ hb).1) _ (ih hv.1)
    intro b hb y hy
    apply hv.2.1 y
    change y ∈ (xs : Bin)
    rw [← A.contents hv.1]
    exact Multiset.mem_of_le (FF.subbin hb) hy

theorem combine_pairwise {α : Type} {R S U : α → α → Prop} {l : List α}
    (hr : l.Pairwise R) (hs : l.Pairwise S) (h : ∀ a b, R a b → S a b → U a b) :
    l.Pairwise U := by
  rw [List.pairwise_iff_get] at hr hs ⊢
  exact fun i j hij => h _ _ (hr _ _ hij) (hs _ _ hij)

theorem protects {A : Online} {f : Choice} (hA : Obeys A f)
    (ord : ∀ r, Scale r → Prior f r age) : Protected A := by
  intro xs hv
  have h1 := link_history hA (ord _ (.inl rfl)) hv
  have h2 := link_history hA (ord _ (.inr (.inl rfl))) hv
  have h3 := link_history hA (ord _ (.inr (.inr rfl))) hv
  have h12 := combine_pairwise h1 h2 (U := fun b c =>
    AtCut (Link (2/9) age) b c ∧ AtCut (Link (5/18) age) b c)
    (fun _ _ => And.intro)
  apply combine_pairwise h12 h3
  intro b c h g t hb hc
  refine ⟨(g t hb hc).1,?_⟩
  intro v hv1 htb htc
  have hu : Link v age (FF.through b t) (FF.through c t) := by
    rcases hv1 with rfl|rfl|rfl
    · exact h.1 t hb hc
    · exact h.2 t hb hc
    exact g t hb hc
  exact hu.2 htb.1 htc.2 (.inr ⟨htb.2,htc.1⟩)

theorem micro_protected {A : Online} {θ : ℝ} (hθ : 1/3 ≤ θ) (hA : Obeys A (Micro θ)) :
    Protected A := by
  apply protects (age:=True) hA
  intro r hr x p b q hf hs
  have he : r ≤ θ := by rcases hr with rfl|rfl|rfl <;> linarith
  exact ⟨fun _ => hf (hs.trans he),fun h => (h trivial).elim⟩

end OBP.EF
