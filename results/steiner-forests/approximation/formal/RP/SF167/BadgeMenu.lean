import RP.SF167.BadgeLimit
namespace R67.Badge
open Finset R67
open Tickets (Page width packed filled pages tags short steps)
variable {D : Type} [Fintype D] [DecidableEq D] [QCode D]
    {X B : Finset (Mask D)} {A L : Finset D}

omit [QCode D] in
theorem protects (hr : Port.Resolves A B) (ht : Port.Resolves L X)
    (hz : ∀ i ∈ X,∀ d ∈ A,i d=0) : Port.Resolves (A ∪ L) (B ∪ X) := by
  intro m hm h0
  rw [rows_union] at hm
  obtain ⟨b,hb,x,hx,rfl⟩ := Submodule.mem_sup.mp hm
  have h1 : ∀ d ∈ A,x d=0 := by
    obtain ⟨c,hc⟩ := mem_rows_iff.mp hx
    rw [← hc]
    intro d hd
    rw [sum_apply]
    exact sum_eq_zero fun i hi => by simp [hz _ hi _ hd]
  have h2 := hr b hb (fun d hd => by
    simpa only [Pi.add_apply,h1 d hd,add_zero] using h0 d (mem_union_left L hd))
  subst b
  simpa only [zero_add] using ht x hx (fun d hd => by
    simpa only [zero_add] using h0 d (mem_union_right A hd))

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P : Finset E} {h : History E} {d n : ℕ}

def sheets (g : Net V E D) (P : Finset E) (h : History E) (d n : ℕ) :=
  pages (displayed g P h n) (wanted g P h d) (2*n) (cap d+1) d

def available (g : Net V E D) (P : Finset E) (h : History E) (d n : ℕ)
    (z : Page (Mask D) D) :=
  filled (displayed g P h n) (wanted g P h d) z

def buyers (g : Net V E D) (P : Finset E) (h : History E) (d n : ℕ)
    (z : Page (Mask D) D) :=
  tags (displayed g P h n) (wanted g P h d) z

def quota (d n : ℕ) :=
  (cap d+1)*width (2*n*(cap d+1)) (2*((cap d+1+1)*d))

theorem submitted (hp : g.Progress P g.cost h) (hd : 0<d) (hn : 0<n) :
    let l := sheets g P h d n
    0 < l.length ∧
    l.length ≤ 1+(g.labels P h).card*(cap d+1)*(2*((cap d+1+1)*d))^2 ∧
    (∀ i ∈ displayed g P h n, short (displayed g P h n) (wanted g P h d) l i ≤
         (l.length:ℚ)/d) ∧
    ∀ z ∈ l,
      available g P h d n z ⊆ displayed g P h n ∧
      (∀ i ∈ available g P h d n z, (buyers g P h d n z i).card ≤ quota d n ∧
        (buyers g P h d n z i).Nonempty ∧ ∀ j ∈ buyers g P h d n z i,i j ≠ 0) ∧
      ∀ A : Finset D,∀ B : Finset (Mask D), Port.Resolves A B →
        ∀ S ⊆ available g P h d n z, (∀ i ∈ S,∀ j ∈ A,i j=0) →
        Port.Resolves (A ∪ S.biUnion (buyers g P h d n z)) (B ∪ S.biUnion (wanted g P h d)) := by
  intro l
  obtain ⟨he,hl,hw,hc⟩ :=
    packed (wanted_exp g P h d n) (exposed_small hp hn) hd
  refine ⟨?_,?_,hw,?_⟩
  · unfold l sheets
    rw [he,steps]
    omega
  · exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (card_filter_le ..))) _)
  intro z hz
  obtain ⟨h1,h2,h3⟩ := hc z hz
  refine ⟨h1,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := h2 _ hi
    refine ⟨ha,?_,hb⟩
    have hi' : i ∈ g.labels P h := (mem_filter.mp (h1 hi)).1
    have hr := h3 {i} (singleton_subset_iff.mpr hi)
    by_contra hem
    apply Net.label_ne hp hi'
    apply hr
    · exact row_mem id (mem_biUnion.mpr ⟨i,mem_singleton_self _,wanted_main i⟩)
    intro j hj
    obtain ⟨i',hi'',hj'⟩ := mem_biUnion.mp hj
    obtain rfl := mem_singleton.mp hi''
    exact (hem ⟨_,hj'⟩).elim
  intro A B hr S hs h0
  apply protects hr (h3 S hs)
  intro x hx j hj
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hx
  exact Classical.byContradiction fun hne => wanted_sub ht j hne (h0 i hi j hj)
end R67.Badge
