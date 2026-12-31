import RP.SF165.Ledger.Flag

namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

def Detected (F : Finset E) (v : E → Mask D) (R : Finset D) (x y : Mask D) :=
  ∀ e ∈ F, ∀ f ∈ F, v e + v f = x + y →
    agrees R (v e) x → agrees R (v f) y → covers x (v e) → covers y (v f) →
    v e = x ∧ v f = y

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem swap (h : Detected F v R x y) : Detected F v R y x :=
  fun e he f hf hs hx hy hu ht => (h f hf e he
    ((add_comm ..).trans (hs.trans (add_comm ..))) hy hx ht hu).symm

def Named (g : Net V E D) (P F : Finset E) (J : Finset V) (R : Finset D) :=
  ∀ d ∈ R, g.target P F d = J

variable [DecidableEq D] {n : ℕ}
include hm hr

theorem residual (ha : a ∈ R) (hb : b ∈ R)
    (hx : x a ≠ 0) (hy : y a = 0) (hz : y b ≠ 0)
    (hl : Local g P F J x) (hl' : Local g P F J y)
    (hk : 4 ≤ n ∨ (x b ≠ 0 ∧ 2 ≤ n)) :
    ∃ S : Finset D, S.card ≤ n ∧ Named g P F J S ∧ Detected F v (R ∪ S) x y := by
  have hi := (hl _ hx).trans (hl' _ hz).symm
  have chosen : ∃ S : Finset D,S.card ≤ n ∧ ∀ u,Match F v a b x y u →
      agrees (R ∪ S) (v u.1) x → ∀ d,¬extra v x y u d := by
    rcases hk with hn|⟨hd,hn⟩
    · obtain ⟨S,hS,h⟩ := four hm hr hi x y
      exact ⟨S,hS.trans hn,fun u hu h' => h _ hu (restrict h' subset_union_right)⟩
    obtain ⟨S,hS,h⟩ := shared hm hr hi x y
    refine ⟨S,hS.trans hn,?_⟩
    intro u hu h'
    exact h u hu (by rw [h' _ (mem_union_left _ hb)];exact hd) (restrict h' subset_union_right)
  obtain ⟨S,hS,hh⟩ := chosen
  refine ⟨S.filter (fun d => g.target P F d = J),(card_filter_le _ _).trans hS,
    fun _ hd => (mem_filter.mp hd).2,?_⟩
  intro e hv f hw hsum hu hz' h₁ h₂
  have h₀ : v e a ≠ 0 := by rw [hu _ (mem_union_left _ ha)];exact hx
  have h₀' : v f b ≠ 0 := by rw [hz' _ (mem_union_left _ hb)];exact hz
  have ht : Match F v a b x y (e,f) :=
    ⟨hv,hw,h₀,(hz' _ (mem_union_left _ ha)).trans hy,h₀',hsum⟩
  exact never_extra ht h₁ h₂ (hh _ ht (localize hm hr ha hx hl hv hu))

def flag (R : Finset D) (x : Mask D) := ∃ d ∈ R,x d ≠ 0
def differ (R : Finset D) (x y : Mask D) := ∃ d ∈ R,x d ≠ y d
def Overlap (R : Finset D) (x y : Mask D) := ∃ d ∈ R,x d ≠ 0 ∧ y d ≠ 0

theorem oriented (ha : flag R x) (hb : flag R y) (hne : differ R x y)
    (hx : Local g P F J x) (hy : Local g P F J y)
    (hn : 4 ≤ n ∨ Overlap R x y ∧ 2 ≤ n) :
    ∃ S : Finset D,S.card ≤ n ∧ Named g P F J S ∧ Detected F v (R ∪ S) x y := by
  have hy' : ∃ b ∈ R,y b ≠ 0 ∧ (4 ≤ n ∨ x b ≠ 0 ∧ 2 ≤ n) := by
    rcases hn with h|⟨⟨d,hd,h1,h2⟩,h⟩
    · obtain ⟨b,hb,he⟩ := hb
      exact ⟨_,hb,he,.inl h⟩
    exact ⟨_,hd,h2,.inr ⟨h1,h⟩⟩
  have hx' : ∃ b ∈ R,x b ≠ 0 ∧ (4 ≤ n ∨ y b ≠ 0 ∧ 2 ≤ n) := by
    rcases hn with h|⟨⟨d,hd,h1,h2⟩,h⟩
    · obtain ⟨b,hb,he⟩ := ha
      exact ⟨_,hb,he,.inl h⟩
    exact ⟨_,hd,h1,.inr ⟨h2,h⟩⟩
  obtain ⟨a,hA,hd⟩ := hne
  by_cases h : y a = 0
  · obtain ⟨b,hB,hb,hc⟩ := hy'
    exact residual hm hr hA hB (fun ht => hd (ht.trans h.symm)) h hb hx hy hc
  have h₀ : x a = 0 := (bit_cases _).resolve_right
    (fun he => hd (he.trans ((bit_cases _).resolve_left h).symm))
  obtain ⟨b,hB,hb,hc⟩ := hx'
  obtain ⟨S,hs,ht,he⟩ := residual hm hr hA hB h h₀ hb hy hx hc
  exact ⟨S,hs,ht,swap he⟩

theorem guard (ha : flag R x) (hx : Local g P F J x) :
    ∃ S : Finset D,S.card ≤ 2 ∧ Named g P F J S ∧
      ∀ e ∈ F,agrees (R ∪ S) (v e) x → covers x (v e) := by
  obtain ⟨a,hA,ha⟩ := ha
  obtain ⟨S,hS,he⟩ := two hm hr a x
  refine ⟨S.filter (fun d => g.target P F d = J),(card_filter_le _ _).trans hS,
    fun _ hd => (mem_filter.mp hd).2,?_⟩
  intro e hj hz
  exact he e (mem_filter.mpr ⟨hj,by rw [hz _ (mem_union_left _ hA)];exact ha⟩)
    (restrict (localize hm hr hA ha hx hj hz) subset_union_right)

end
end R65.Test
