import EF.Rule

/-! Common interface for Any-Fit rules with a preference test. -/
namespace OBP.EF

abbrev Choice := Item → List Bin → Bin → List Bin → Prop

inductive Takes (f : Choice) (x : Item) : List Bin → List Bin → Prop
  | fresh (l : List Bin) (h : ∀ b ∈ l, ¬Can b x) : Takes f x l ({x} :: l)
  | reuse (p : List Bin) (b : Bin) (q : List Bin) (hc : Can b x)
      (he : f x p b q) : Takes f x (p ++ b :: q) (p ++ (x ::ₘ b) :: q)

def Obeys (A : Online) (f : Choice) : Prop :=
  ∀ x xs, Valid (x::xs) → Takes f x (A.run xs) (A.run (x::xs))

def earliest : Choice := fun x p b q => ∀ c ∈ p ++ b :: q, Can c x → Before b c

theorem IsEF.obeys {A : Online} (h : IsEF A) : Obeys A earliest := by
  intro x xs hv
  have hm := h x xs hv
  generalize A.run xs = bs at hm ⊢
  generalize A.run (x::xs) = cs at hm ⊢
  cases hm with
  | fresh _ hn => exact .fresh _ hn
  | reuse p b q hc he => exact .reuse p b q hc he

def Dead (l : List Bin) (t : ℝ) : Prop := ∀ b ∈ l, ∃ y ∈ b, y.d < t

def Ready (A : Online) (xs : List Item) (k : ℕ) (t : ℝ) : Prop :=
  Valid xs ∧ (∀ y ∈ xs, y.a ≤ t) ∧ Dead (A.run xs) t ∧ (A.run xs).length = k

theorem Dead.block {l : List Bin} {t : ℝ} (h : Dead l t) {x : Item} (hx : x.a = t) :
    ∀ b ∈ l, ¬Can b x := by
  intro b hb hc
  obtain ⟨y,hy,hd⟩ := h b hb
  exact hd.not_ge (hx ▸ hc.2 y hy)

theorem Dead.later {l : List Bin} {t u : ℝ} (h : Dead l t) (ht : t ≤ u) : Dead l u := by
  intro b hb
  obtain ⟨y,hy,hd⟩ := h b hb
  exact ⟨y,hy,hd.trans_le ht⟩

theorem Ready.nil (A : Online) (t : ℝ) : Ready A [] 0 t :=
  ⟨trivial,by simp,by simp [A.nil,Dead],by simp [A.nil]⟩

theorem Ready.later {A : Online} {xs k t u} (h : Ready A xs k t) (ht : t ≤ u) : Ready A xs k u :=
  ⟨h.1,fun y hy => (h.2.1 y hy).trans ht,h.2.2.1.later ht,h.2.2.2⟩

theorem Takes.new {f : Choice} {x : Item} {l r} (s : Takes f x l r)
    (no : ∀ b ∈ l, ¬Can b x) : r = {x} :: l := by
  cases s with
  | fresh => rfl
  | reuse p b q hc _ => exact (no b (by simp) hc).elim

/-- A sufficient test for the most recently used record at the front.
No deeper choice is permitted by the specified policy. -/
theorem Takes.head {f : Choice} {x : Item} {b : Bin} {l r}
    (s : Takes f x (b::l) r) (hc : Can b x)
    (no : ∀ p a q, l = p ++ a :: q → Can a x → ¬ f x (b :: p) a q) :
    r = (x ::ₘ b) :: l := by
  generalize he : b :: l = ls at s
  cases s with
  | fresh _ hn => exact (hn b (by rw [← he]; simp) hc).elim
  | reuse p a q ha hh =>
    cases p with
    | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj he; rfl
    | cons c p =>
      obtain ⟨rfl,hl⟩ := List.cons.inj he
      exact (no p a q hl ha hh).elim

theorem Takes.only {f : Choice} {x : Item} {b : Bin} {l r}
    (s : Takes f x (b::l) r) (hc : Can b x) (no : ∀ c ∈ l, ¬Can c x) :
    r = (x ::ₘ b) :: l :=
  s.head hc (fun _ a _ e h => (no a (by rw [e]; simp) h).elim)

def Prefix (xs : List Item) (t : ℝ) := Valid xs ∧ ∀ y ∈ xs, y.a ≤ t

theorem Prefix.more {xs : List Item} {t : ℝ} (h : Prefix xs t) {x : Item}
    (_ht : 0 ≤ t) (ha : x.a = t) (hd : t ≤ x.d) (hs : 0 < x.s) (hu : x.s ≤ 1) :
    Prefix (x::xs) t := by
  refine ⟨⟨h.1,?_,by rwa [ha],hs,hu⟩,?_⟩
  · rw [ha]; exact h.2
  exact List.forall_mem_cons.mpr ⟨ha.le,h.2⟩

/-- A batch of point windows, at successive times. -/
noncomputable def points (t e : ℝ) : ℕ → List Item → List Item
  | 0, xs => xs
  | k+1, xs => ⟨t+k,t+k,e⟩ :: points t e k xs

theorem Ready.points {A : Online} {f : Choice} (hA : Obeys A f)
    {xs m t} (g : Ready A xs m t) (ht : 0 ≤ t)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (k : ℕ) :
    Ready A (EF.points t e k xs) (m+k) (t+k) := by
  induction k with
  | zero => simpa [EF.points]
  | succ k ih =>
    let x : Item := ⟨t+k,t+k,e⟩
    have pre : Prefix (EF.points t e k xs) (t+k) := ⟨ih.1,ih.2.1⟩
    have hy := pre.more (x:=x) (by positivity) rfl le_rfl he he'
    have hs := (hA _ _ hy.1).new (ih.2.2.1.block rfl)
    rw [EF.points]
    have tlt : t+(k:ℝ) < t+↑(k+1) := by push_cast; linarith
    refine ⟨hy.1,fun y hm => (hy.2 y hm).trans tlt.le,?_,?_⟩
    · change Dead (A.run (x :: EF.points t e k xs)) _
      rw [hs]
      exact List.forall_mem_cons.mpr ⟨⟨x,by simp,tlt⟩,ih.2.2.1.later tlt.le⟩
    · change (A.run (x :: EF.points t e k xs)).length = _
      rw [hs,List.length_cons,ih.2.2.2, Nat.add_assoc]

end OBP.EF
