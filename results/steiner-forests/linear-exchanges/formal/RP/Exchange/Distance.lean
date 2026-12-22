import RP.Exchange.Routes
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} (g : Research.PhysicalGraph V E) (c : E → ℕ)
def Bounded (B : ℕ) := ∀ x y : V, ∃ k, Trip g c x y k ∧ k ≤ B
def distance (p : V × V) : ℕ :=
  if h : ∃ k, Trip g c p.1 p.2 k then Nat.find h else 0

theorem upper_dist {x y : V} {l : ℕ} (h : Trip g c x y l) :
    distance g c (x,y) ≤ l := by
  rw [distance,dite_eq_left (show ∃ k, Trip g c x y k from ⟨l,h⟩)]
  exact Nat.find_min' _ h

variable {g c} {B : ℕ}
theorem Bounded.shortest (hb : Bounded g c B) (p : V × V) :
    Trip g c p.1 p.2 (distance g c p) := by
  obtain ⟨k,hk,_⟩ := hb p.1 p.2
  rw [distance,dite_eq_left (show ∃ k, Trip g c p.1 p.2 k from ⟨_,hk⟩)]
  exact Nat.find_spec _
theorem Bounded.bound (hb : Bounded g c B) (p : V × V) : distance g c p ≤ B := by
  obtain ⟨k,hk,hl⟩ := hb p.1 p.2
  exact (upper_dist g c hk).trans hl
theorem Bounded.metric (hb : Bounded g c B) (hc : ∀ e, 0 < c e) :
    (∀ x y, distance g c (x,y) = 0 ↔ x=y) ∧
    (∀ x y, distance g c (x,y) = distance g c (y,x)) ∧
    ∀ x y z, distance g c (x,z) ≤ distance g c (x,y) + distance g c (y,z) := by
  refine ⟨?_,fun x y => le_antisymm (upper_dist _ _ (hb.shortest (y,x)).reverse)
    (upper_dist _ _ (hb.shortest (x,y)).reverse),
    fun x y z => upper_dist _ _ ((hb.shortest (x,y)).join (hb.shortest (y,z)))⟩
  intro x y
  constructor
  · exact zero_trip g c hc (hb.shortest (x,y))
  · rintro rfl; exact Nat.eq_zero_of_le_zero (upper_dist _ _ (.stay x))

variable [DecidableEq E]
def Bounded.path (hb : Bounded g c B) (p : V × V) :=
  (witness g c (hb.shortest p)).choose

theorem Bounded.routes (hb : Bounded g c B) (p : V × V) :
    g.Reach (onSet (hb.path p)) p.1 p.2 ∧ amount c (hb.path p) ≤ distance g c p :=
  (witness g c (hb.shortest p)).choose_spec

theorem Bounded.direct (hb : Bounded g c B) (e : E)
    (cut : ∀ S : Finset E, g.Reach (onSet S) (g.ends e).1 (g.ends e).2 →
      c e ≤ amount c S) :
    distance g c (g.ends e) = c e := by
  obtain ⟨h₁,h₂⟩ := hb.routes (g.ends e)
  exact le_antisymm (upper_dist _ _ (.edge e)) ((cut _ h₁).trans h₂)

variable {d b n : ℕ} (m : ℕ)
def lengthCap (n : ℕ) := 2*(n+3)
def diameter (m n : ℕ) := lengthCap n*(m+1)
namespace Diagram
variable (G : Diagram d b n)
theorem one_edge (e : Old d b n) :
    Trip G.graph (price m) (node e) (parent e) (oldRate m e.2) :=
  .edge (Sum.inl e)
theorem spine_short (i : Arm d b) (j : Stem n) :
    ∃ k, Trip G.graph (price m) (node (sp i j)) root k ∧ k ≤ (j.val+1)*(m+1) := by
  have unit (p : Stem n) : oldRate m (sp i p).2 ≤ m+1 := by
    simp [sp,oldRate]
    split <;> omega
  induction j using Fin.induction with
  | zero =>
    refine ⟨_,G.one_edge m (sp i 0),?_⟩
    simpa using unit 0
  | succ j ih =>
    obtain ⟨k,hk,hc⟩ := ih
    have h := G.one_edge m (sp i j.succ)
    have he : parent (sp i j.succ) = node (sp i j.castSucc) := by
      simp [parent,sp,up]; rfl
    rw [he] at h
    refine ⟨_,h.join hk,?_⟩
    simp only [Fin.val_castSucc,Fin.val_succ] at hc ⊢
    nlinarith only [hc,unit j.succ]

theorem leaf_short (x : Leaf d b n) :
    ∃ k, Trip G.graph (price m) (terminal x) root k ∧ k ≤ (n+2)*(m+1) := by
  obtain ⟨k,hk,hc⟩ := G.spine_short m x.1 (atPos x.2)
  have hu : oldRate m (leafId x).2 ≤ m+1 := by
    rcases x with ⟨i,j|t⟩ <;> simp [leafId,oldRate]
  refine ⟨_,(G.one_edge m (leafId x)).join hk,?_⟩
  have h₁ := hc.trans (Nat.mul_le_mul_right (m+1) (atPos x.2).isLt)
  nlinarith only [hu,h₁]

theorem root_short (hd : 0 < d) (x : Vertex d b n) :
    ∃ k, Trip G.graph (price m) x root k ∧ k ≤ (n+3)*(m+1) := by
  rcases x with (_|⟨i,j|t⟩)|p
  · exact ⟨_,.stay _,Nat.zero_le _⟩
  · obtain ⟨k,hk,hc⟩ := G.spine_short m i j
    exact ⟨k,hk,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨k,hk,hc⟩ := G.leaf_short m (i,t)
    exact ⟨k,hk,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · let z : Rail d := ⟨0,hd⟩
    let y := G.contact p z
    obtain ⟨k,hk,hc⟩ := G.leaf_short m y
    have h : Trip G.graph (price m) (terminal y) (center (G.supplier y)) (m+1) :=
      .edge (Sum.inr y)
    rw [show G.supplier y = p from G.supply ..] at h
    exact ⟨_,h.reverse.join hk,by nlinarith⟩

theorem cap (hd : 0 < d) : Bounded G.graph (price m) (diameter m n) := by
  intro x y
  obtain ⟨a,ha,hx⟩ := G.root_short m hd x
  obtain ⟨b,hb,hy⟩ := G.root_short m hd y
  exact ⟨_,ha.join hb.reverse,by unfold diameter lengthCap; nlinarith⟩

theorem no_discount (hd : 2 ≤ d) (e : Old d b n) :
    distance G.graph (price m) (node e,parent e) = oldRate m e.2 := by
  apply (G.cap m (by omega)).direct (Sum.inl e)
  intro S hs
  by_cases hh : Sum.inl e ∈ S
  · exact amount_one _ hh
  by_cases hn : ∃ x, Sum.inr x ∈ S
  · obtain ⟨x,hx⟩ := hn
    apply le_trans _ (amount_one (price m) hx)
    change oldRate m e.2 ≤ m+1
    rcases e with ⟨i,j|p|q⟩ <;> simp [oldRate]
    split <;> omega
  have hu : S ⊆ tagSet {e} ∅ := by
    rintro (j|x) hj
    · have he : j ≠ e := fun t => hh (t ▸ hj)
      simpa [tagSet] using he
    exact (hn ⟨_,hj⟩).elim
  have h := larger _ hu hs
  rw [tagSet,on_listed] at h
  exact (G.old_acyclic hd e h).elim

end Diagram
end
end Exchange
