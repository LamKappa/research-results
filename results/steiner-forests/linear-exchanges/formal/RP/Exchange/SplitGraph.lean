import RP.Exchange.Chain

/-! All incidences have their own ports. Each terminal also has a different
port for every possible partner rail. A pair across the two ends of every
old chain enforces minimality after resolution. -/
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ}
abbrev Port (d b n : ℕ) := (Edge d b n × Bool) ⊕ (Leaf d b n × Rail d)
variable (g : Diagram d b n)
def owner : Port d b n → Vertex d b n
  | .inl (e,false) => (g.graph.ends e).1
  | .inl (e,true) => (g.graph.ends e).2
  | .inr (x,_) => terminal x
abbrev Vtx := Point (owner g)
abbrev Arc := Edge d b n ⊕ Link (owner g)
def pin (e : Edge d b n) (i : Bool) := place (owner g) (.inl (e,i))
def requestAt (x : Leaf d b n) (a : Rail d) := place (owner g) (.inr (x,a))
def graph : Research.PhysicalGraph (Vtx g) (Arc g) where
  ends := Sum.elim (fun e => (pin g e false,pin g e true))
    (fun l => (left (owner g) l,right (owner g) l))

def oldPoint (v : Vertex d b n) := ∃ a : Part d b n, v = .inl a
def pair (u v : Vtx g) : Prop :=
  (∃ a : Part d b n, u = first (owner g) (.inl a) ∧ v = last (owner g) (.inl a)) ∨
  (∃ a : Part d b n, v = first (owner g) (.inl a) ∧ u = last (owner g) (.inl a)) ∨
   ∃ x y, x ≠ y ∧ g.supplier x = g.supplier y ∧
     u = requestAt g x y.1.1 ∧ v = requestAt g y x.1.1

theorem symmetric {u v : Vtx g} (h : pair g u v) : pair g v u := by
  rcases h with h|h|⟨x,y,hxy,he,hu,hv⟩
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr ⟨y,x,Ne.symm hxy,he.symm,hv,hu⟩)

theorem no_loop {u v : Vtx g} (h : pair g u v) : u ≠ v := by
  rcases h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩|⟨x,y,hxy,_,rfl,rfl⟩
  · exact distinct_ends (owner g) (.inl a) (.inl a)
  · exact Ne.symm (distinct_ends (owner g) (.inl a) (.inl a))
  exact fun he => hxy (congrArg Prod.fst (Sum.inr.inj (inject_place _ he)))

theorem unique {u v w : Vtx g} (h : pair g u v) (h' : pair g u w) : v = w := by
  rcases h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩|⟨x,y,hxy,he,rfl,rfl⟩ <;>
    rcases h' with ⟨c,hc,rfl⟩|⟨c,rfl,hc⟩|⟨z,t,hzt,he',hc,rfl⟩
  · rw [inject_first _ hc]
  · exact (distinct_ends _ _ _ hc).elim
  · exact (place_first _ _ _ hc.symm).elim
  · exact (distinct_ends _ _ _ hc.symm).elim
  · rw [inject_last _ hc]
  · exact (place_last _ _ _ hc.symm).elim
  · exact (place_first _ _ _ hc).elim
  · exact (place_last _ _ _ hc).elim
  · obtain ⟨rfl,hh⟩ := Prod.mk.inj (Sum.inr.inj (inject_place _ hc))
    have hy := g.located y
    rw [hh,← he,he',g.located] at hy
    rw [hy]

def incident (v : Vtx g) := (univ : Finset (Arc g)).filter fun e =>
  ((graph g).ends e).1 = v ∨ ((graph g).ends e).2 = v

theorem degree (v : Vtx g) : (incident g v).card ≤ 3 := by
  let l := univ.filter fun e => left (owner g) e = v
  let r := univ.filter fun e => right (owner g) e = v
  let p := univ.filter fun e : Edge d b n => pin g e false = v ∨ pin g e true = v
  have hl : l.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    inject_left _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hr : r.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    inject_right _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hu : ∀ e ∈ p, ∃ i, pin g e i = v := by
    intro e he
    rcases (mem_filter.mp he).2 with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have hp : p.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,hi⟩ := hu x hx
    obtain ⟨j,hj⟩ := hu y hy
    exact congrArg Prod.fst (Sum.inl.inj (inject_place _ (hi.trans hj.symm)))
  have hs : incident g v ⊆ p.image Sum.inl ∪ (l ∪ r).image Sum.inr := by
    rintro (e|a) h
    · exact mem_union_left _ (mem_image_of_mem _ (show e ∈ p from
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩))
    apply mem_union_right
    exact mem_image_of_mem _ (show a ∈ l ∪ r from mem_union.mpr
      ((mem_filter.mp h).2.imp (fun x => mem_filter.mpr ⟨mem_univ _,x⟩)
        fun x => mem_filter.mpr ⟨mem_univ _,x⟩))
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  exact (Nat.add_le_add card_image_le (card_image_le.trans (card_union_le ..))).trans
    (by omega)

def small := Fintype.card (Link (owner g))
def multiplier := 8*(small g + 1)
def weight (m : ℕ) : Arc g → ℕ := Sum.elim (fun e => multiplier g * price m e) (fun _ => 1)

theorem unit_pos : 0 < multiplier g := by unfold multiplier;omega
theorem weight_pos (m : ℕ) (hm : 4 ≤ m) (e : Arc g) : 0 < weight g m e := by
  cases e with
  | inl p => exact Nat.mul_pos (unit_pos _) (positive m hm p)
  | inr => exact Nat.zero_lt_one

theorem order_le : Fintype.card (Vtx g) ≤ (6+d)*Fintype.card (Vertex d b n) := by
  have hv : Fintype.card (Vertex d b n) = Fintype.card (Old d b n) + 1 + Fintype.card (Hub d b) := by
    rw [Fintype.card_sum,Fintype.card_option]
  have hx : Fintype.card (Leaf d b n) ≤ Fintype.card (Old d b n) := by
    rw [leaf_size,Fintype.card_prod,branch_size,arm_size]
    exact Nat.mul_le_mul_left _ (by omega)
  have he : Fintype.card (Edge d b n) ≤ 2*Fintype.card (Vertex d b n) := by
    rw [Fintype.card_sum];omega
  have hl : Fintype.card (Leaf d b n) ≤ Fintype.card (Vertex d b n) := by omega
  rw [count_points,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_right d hl]

theorem order_ge : Fintype.card (Vertex d b n) ≤ Fintype.card (Vtx g) := by
  rw [count_points];omega

end
end Exchange.Resolved
