import RP.Exchange.SplitGraph
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ} (g : Diagram d b n)

def material (S : Finset (Arc g)) : Finset (Edge d b n) :=
  univ.filter fun e => Sum.inl e ∈ S
def internal (S : Finset (Arc g)) : Finset (Link (owner g)) :=
  univ.filter fun e => Sum.inr e ∈ S
def allChains (Q : Finset (Edge d b n)) : Finset (Arc g) :=
  univ.filter (Sum.elim (fun e => e ∈ Q) (fun _ => True))
def basic : Finset (Arc g) :=
  univ.filter (Sum.elim (fun e => e ∈ Retained ∅) (fun l : Link (owner g) => oldPoint l.1))

@[simp] theorem mat (S : Finset (Arc g)) (e : Edge d b n) :
    e ∈ material g S ↔ Sum.inl e ∈ S := by simp [material]
@[simp] theorem int (S : Finset (Arc g)) (e : Link (owner g)) :
    e ∈ internal g S ↔ Sum.inr e ∈ S := by simp [internal]
@[simp] theorem basic_inl (e : Edge d b n) :
    Sum.inl e ∈ basic g ↔ e ∈ Retained (∅ : Finset (Old d b n)) := by simp [basic]
@[simp] theorem basic_inr (a : Link (owner g)) :
    Sum.inr a ∈ basic g ↔ oldPoint a.1 := by simp [basic]
@[simp] theorem all_inl (Q : Finset (Edge d b n)) (e : Edge d b n) :
    Sum.inl e ∈ allChains g Q ↔ e ∈ Q := by simp [allChains]
@[simp] theorem all_inr (Q : Finset (Edge d b n)) (l : Link (owner g)) :
    Sum.inr l ∈ allChains g Q := by simp [allChains]

@[simp] theorem base_mat : material g (basic g) = Retained ∅ := by ext;simp
@[simp] theorem all_mat (Q : Finset (Edge d b n)) : material g (allChains g Q) = Q := by ext;simp
@[simp] theorem all_int (Q : Finset (Edge d b n)) : internal g (allChains g Q) = univ := by ext;simp

def usable (S : Finset (Arc g)) := (graph g).Feasible (onSet S) (pair g)
def spent (m : ℕ) (S : Finset (Arc g)) := amount (weight g m) S

theorem cost_split (m : ℕ) (S : Finset (Arc g)) :
    spent g m S = multiplier g * amount (price m) (material g S) + (internal g S).card := by
  unfold spent amount
  have eq : S = univ.filter fun x => x ∈ S := by simp
  conv => lhs; rw [eq,sum_filter,Fintype.sum_sum_type]
  rw [material,sum_filter,mul_sum]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero]
  rw [sum_indicator,mul_one]
  rfl

theorem cost_cap (m : ℕ) (S : Finset (Arc g)) :
    spent g m S ≤ multiplier g * amount (price m) (material g S) + small g :=
  (cost_split ..).trans_le (Nat.add_le_add_left (card_le_univ _) _)

theorem project {S : Finset (Arc g)} {u v : Vtx g}
    (h : (graph g).Reach (onSet S) u v) :
    g.graph.Reach (onSet (material g S)) u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | @snoc x y _ hs ih =>
    obtain ⟨e,he,heq⟩ := hs
    have hx : g.graph.Reach (onSet (material g S))
        ((graph g).ends e).1.1 ((graph g).ends e).2.1 := by
      rcases e with e|a
      · exact .snoc .refl ⟨e,is_on.mpr ((mat g _ _).mpr (is_on.mp he)),.inl rfl⟩
      exact .refl
    apply Research.PhysicalGraph.Reach.trans _ ih
    rcases heq with hh|hh <;> rw [hh] at hx
    · exact hx
    exact backwards _ hx

theorem original {S : Finset (Arc g)} (hf : usable g S) :
    g.graph.Feasible (onSet (material g S)) g.requested := by
  rintro _ _ ⟨x,y,rfl,rfl,hxy⟩
  by_cases h : x = y
  · rw [h];exact .refl
  exact project g (hf (.inr (.inr ⟨x,y,h,hxy,rfl,rfl⟩)))

abbrev path (S : Finset (Arc g)) := (graph g).Reach (onSet S)
theorem access {S : Finset (Arc g)} (p : Vtx g)
    (hf : ∀ a : Link (owner g), a.1 = p.1 → Sum.inr a ∈ S) :
    path g S (first (owner g) p.1) p := by
  rcases p with ⟨v,j⟩
  induction j using Fin.induction with
  | zero => exact .refl
  | succ j ih =>
    exact (ih hf).snoc ⟨Sum.inr ⟨v,j⟩,is_on.mpr (hf _ rfl),.inl rfl⟩

theorem walk_in {S : Finset (Arc g)} (e : Edge d b n) (he : Sum.inl e ∈ S)
    (hl : ∀ i : Bool, ∀ a : Link (owner g), a.1 = (pin g e i).1 → Sum.inr a ∈ S) :
    path g S (first (owner g) (g.graph.ends e).1) (first (owner g) (g.graph.ends e).2) :=
  Research.PhysicalGraph.Reach.trans _ ((access g _ (hl false)).snoc
    ⟨Sum.inl e,is_on.mpr he,.inl rfl⟩) (backwards _ (access g _ (hl true)))

theorem lift_all {Q : Finset (Edge d b n)} {x y}
    (h : g.graph.Reach (onSet Q) x y) :
    path g (allChains g Q) (first (owner g) x) (first (owner g) y) := by
  induction h with
  | refl => exact .refl
  | snoc _ he ih =>
    obtain ⟨e,hp,heq⟩ := he
    have hh := walk_in g e ((all_inl g _ _).mpr (is_on.mp hp)) (fun _ _ _ => all_inr ..)
    apply Research.PhysicalGraph.Reach.trans _ ih
    rcases heq with h'|h' <;> rw [h'] at hh
    · exact hh
    exact backwards _ hh

theorem lift_feasible {Q : Finset (Edge d b n)} (h : g.graph.Feasible (onSet Q) g.requested) :
    usable g (allChains g Q) := by
  rintro _ _ (⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨x,y,_,he,rfl,rfl⟩)
  · exact access g (last (owner g) (.inl v)) (fun _ _ => all_inr g Q _)
  · exact backwards _ (access g (last (owner g) (.inl v)) (fun _ _ => all_inr g Q _))
  have hl := lift_all g (h ⟨x,y,rfl,rfl,he⟩)
  exact Research.PhysicalGraph.Reach.trans _
    (backwards _ (access g (requestAt g x y.1.1) (fun _ _ => all_inr g Q _)))
    (Research.PhysicalGraph.Reach.trans _ hl (access g (requestAt g y x.1.1) (fun _ _ => all_inr g Q _)))

end
end Exchange.Resolved
