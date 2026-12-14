import EF.Rules
import EF.Reserve

/-! Two classes: prioritize a feasible bin that already contains an item
of size at most p whenever possible. A fixed legal refinement witnesses
failure of a guarantee uniform over tie-breaks. -/

namespace OBP.EF
namespace Binary

def Two (p : ℝ) : Choice := fun x l b r =>
  ∀ c ∈ l ++ b :: r, Can c x → Small p c → Small p b

def Prefer (p : ℝ) (x : Item) (b c : Bin) := Can c x ∧ (Small p b → Small p c)

def Tie (p : ℝ) : Choice := fun x l b r =>
  Two p x l b r ∧
  (x.s ≤ 1/1000 → ∀ c ∈ r, ¬Prefer p x b c) ∧
  (1/1000 < x.s → ∀ c ∈ l, ¬Prefer p x b c)

theorem select (P : Bin → Prop) (l : List Bin) (h : ∃ b ∈ l, P b) :
    (∃ a b c, l = a ++ b :: c ∧ P b ∧ ∀ d ∈ c, ¬P d) ∧
    (∃ a b c, l = a ++ b :: c ∧ P b ∧ ∀ d ∈ a, ¬P d) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases ht : ∃ b ∈ l, P b
    · obtain ⟨⟨a,b,c,e,hb,hc⟩,⟨u,v,w,g,hv,hu⟩⟩ := ih ht
      refine ⟨⟨x::a,b,c,by rw [e]; rfl,hb,hc⟩,?_⟩
      by_cases hx : P x
      · exact ⟨[],x,l,rfl,hx,by simp⟩
      exact ⟨x::u,v,w,by rw [g]; rfl,hv,List.forall_mem_cons.mpr ⟨hx,hu⟩⟩
    obtain ⟨b,hb,hp⟩ := h
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨⟨[],b,l,rfl,hp,fun d hd h' => ht ⟨d,hd,h'⟩⟩,⟨[],b,l,rfl,hp,by simp⟩⟩
    exact (ht ⟨b,hb,hp⟩).elim

theorem possible (p : ℝ) : Possible (Tie p) := by
  intro x l
  by_cases hc : ∃ c ∈ l, Can c x
  · let good : Bin → Prop := fun b =>
      Can b x ∧ (∀ c ∈ l, Can c x → Small p c → Small p b)
    have h : ∃ b ∈ l, good b := by
      by_cases he : ∃ b ∈ l, Can b x ∧ Small p b
      · obtain ⟨b,hb,hc,hs⟩ := he
        exact ⟨b,hb,hc,fun _ _ _ _ => hs⟩
      obtain ⟨b,hb,hc⟩ := hc
      exact ⟨b,hb,hc,fun c h1 h2 h3 => (he ⟨c,h1,h2,h3⟩).elim⟩
    have test {b c} (hb : good b) (hp : Prefer p x b c) : good c :=
      ⟨hp.1,fun y hy ca sm => hp.2 (hb.2 y hy ca sm)⟩
    rcases le_or_gt x.s (1/1000) with hs|hs
    · obtain ⟨a,b,c,e,hb,hn⟩ := (select good l h).1
      rw [e]
      exact ⟨_,.reuse a b c hb.1 ⟨by unfold Two; rw [← e]; exact hb.2,
        fun _ d hd h' => hn d hd (test hb h'),fun g => (hs.not_gt g).elim⟩⟩
    obtain ⟨a,b,c,e,hb,hn⟩ := (select good l h).2
    rw [e]
    exact ⟨_,.reuse a b c hb.1 ⟨by unfold Two; rw [← e]; exact hb.2,
      fun g => (hs.not_ge g).elim,fun _ d hd h' => hn d hd (test hb h')⟩⟩
  exact ⟨_,.fresh l (fun b hb hc' => hc ⟨b,hb,hc'⟩)⟩

theorem two_of_tie {A : Online} {p : ℝ} (h : Obeys A (Tie p)) :
    Obeys A (Two p) := by
  intro x xs hv
  have s := h x xs hv
  generalize A.run xs = l at s ⊢
  generalize A.run (x::xs) = r at s ⊢
  cases s with
  | fresh _ hn => exact .fresh _ hn
  | reuse a b c hc he => exact .reuse a b c hc he.1

theorem front {b : Bin} {x : Item} {l r : List Bin} {p : ℝ}
    (s : Takes (Tie p) x (b::l) r) (hc : Can b x) (hs : 1/1000 < x.s)
    (h : ∀ c ∈ l, Can c x → Small p c → Small p b) :
    r = (x ::ₘ b) :: l := by
  apply s.head hc
  intro a c q e cc ht
  exact ht.2.2 hs b (by simp) ⟨hc,h c (by rw [e]; simp) cc⟩

/-- When no feasible bin is in the smaller class, the unit-sized
tie-break selects a specified oldest feasible bin. -/
theorem back {b : Bin} {x : Item} {l r q : List Bin} {p : ℝ}
    (s : Takes (Tie p) x (l ++ b::q) r) (hc : Can b x) (hs : x.s ≤ 1/1000)
    (hn : ∀ c ∈ l, ¬Small p c) (hd : ∀ c ∈ q, ¬Can c x) :
    r = l ++ (x ::ₘ b) :: q := by
  generalize he : l ++ b::q = input at s
  cases s with
  | fresh _ h => exact (h b (by rw [← he]; simp) hc).elim
  | reuse u c v cc h =>
    rcases List.append_eq_append_iff.mp he with ⟨r,hu,hr⟩|⟨r,hl,hr⟩
    · cases r with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hr
        rw [hu,List.append_nil]
      | cons d r =>
        obtain ⟨rfl,heq⟩ := List.cons.inj hr
        exact (hd c (by rw [heq]; simp) cc).elim
    cases r with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hr
      rw [hl,List.append_nil]
    | cons d r =>
      obtain ⟨rfl,heq⟩ := List.cons.inj hr
      exact (h.2.1 hs b (by rw [heq]; simp)
        ⟨hc,fun sc => (hn c (by rw [hl]; simp) sc).elim⟩).elim

end Binary
end OBP.EF
