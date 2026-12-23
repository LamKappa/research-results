import StaticCore.KruskalCost
namespace OnlineRTSP.Network

variable {I J : Type}

theorem commute (l : List I) (m : List J) (f : I → J → Rat) :
    sumOn l (fun i => sumOn m (f i))= sumOn m (fun j => sumOn l (fun i => f i j)) := by
  induction l with
  | nil =>
    change (0:Rat) = sumOn m (fun _ => 0)
    rw [sumOn_constant,Rat.mul_zero]
  | cons a l ih =>
    change sumOn m (f a)+sumOn l _ = sumOn m (fun j => f a j + sumOn l (fun i => f i j))
    rw [sumOn_add,ih]

theorem all_zero (l : List I) : sumOn l (fun _ => 0) = 0 := by rw [sumOn_constant,Rat.mul_zero]

theorem sum_left (l : List I) (a : Rat) (f : I → Rat) :
    sumOn l (fun i => a*f i) = a*sumOn l f := by
  rw [Rat.mul_comm a,←sum_scale]
  exact sumOn_congr _ (fun _ _ => Rat.mul_comm ..)

theorem nn_sum {f : I → Rat} {l : List I} (n : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ sumOn l f := by
  rw [←all_zero l];exact sumOn_mono _ n

variable {V : Type}
def edgeCut (c : V → Bool) (e : Edge V) (x : Rat) := if c e.1=c e.2 then 0 else x
def boundary (l : Graph V) (x : Edge V → Rat) (c : V → Bool) :=
  sumOn l (fun e => edgeCut c e (x e))

structure CutPoint (vs : List V) (l : Graph V) (x : Edge V → Rat) : Prop where
  on : Local vs l
  nonneg : ∀ e ∈ l, 0 ≤ x e
  large : ∀ c : V → Bool, (∃ a ∈ vs, c a=true) → (∃ a ∈ vs, c a=false) →
    2 ≤ boundary l x c

variable [DecidableEq V] {vs roots : List V} {r : V} {l : Graph V} {x : Edge V → Rat}

theorem indicator_le_one {free : List V} (h : free.Nodup) (a : V)
    {u : Rat} (n : 0 ≤ u) : sumOn free (fun k => if a=k then u else 0) ≤ u := by
  induction free with
  | nil => exact n
  | cons i f ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp h
    change (if a=i then u else 0)+sumOn f _ ≤ _
    by_cases e : a=i
    · subst i
      have t : sumOn f (fun k => if a=k then u else 0) = 0 := by
        refine Eq.trans ?_ (all_zero f)
        exact sumOn_congr _ (fun k m => ite_eq_right (show a ≠ k by intro eq;subst k;contradiction))
      rw [ite_eq_left rfl,t,Rat.add_zero];exact Rat.le_refl
    · rw [ite_eq_right e,Rat.zero_add];exact ih d

def isClass (p : Marking V) (k u : V) := decide (p.label u=k)

theorem two_sides (p : Marking V) (nd : p.free.Nodup) (e : Edge V)
    {u : Rat} (nonneg : 0 ≤ u) :
    sumOn p.free (fun i => edgeCut (isClass p i) e u) ≤ gate p e u*2 := by
  by_cases eq : p.label e.1 = p.label e.2
  · simp only [edgeCut,isClass,eq,gate,ite_true,all_zero]
    grind
  · have t (i : V) : edgeCut (isClass p i) e u ≤
      (if p.label e.1=i then u else 0) + (if p.label e.2=i then u else 0) := by
      unfold edgeCut isClass
      grind
    have a := sumOn_mono p.free (fun i _ => t i)
    rw [sumOn_add] at a
    have b := indicator_le_one nd (p.label e.1) nonneg
    have c := indicator_le_one nd (p.label e.2) nonneg
    rw [gate,ite_eq_right eq];grind

theorem partition_capacity (h : CutPoint vs l x) {p : Marking V} (ok : Recognized vs roots r p) :
    (p.free.length:Rat) ≤ mass p l x := by
  have crossing (i) (m : i ∈ p.free) : 2 ≤ boundary l x (isClass p i) := by
    apply h.large
    · obtain ⟨u,v,k⟩ := ok.used i m
      exact ⟨u,v,decide_eq_true k⟩
    · have ne : p.label r ≠ i := by
        rw [ok.rootLabel _ ok.root]
        intro e;exact ok.excluded (e ▸ m)
      exact ⟨r,ok.included ok.root,decide_eq_false ne⟩
  have v := sumOn_mono p.free crossing
  unfold boundary at v
  rw [sumOn_constant,commute] at v
  have b := sumOn_mono l (fun e m => two_sides p ok.distinct e (h.nonneg e m))
  rw [sum_scale] at b
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans v b) (by grind : (0:Rat)<2)

theorem fractional_tree (h : CutPoint vs l x) (roots : List V) (r : V) :
    Fractional vs roots r l x := ⟨h.on,h.nonneg,fun _ u => partition_capacity h u⟩

theorem tree_from_lp {w : Edge V → Rat} (h : CutPoint vs l x)
    (root : r ∈ roots) (incl : roots ⊆ vs) (nd : vs.Nodup)
    (nonnegative : ∀ e, Within vs e → 0 ≤ w e) :
    sumOn (rootedForest vs roots r w) w ≤ pay l x w :=
  forest_cost (fractional_tree h _ _) root incl nd nonnegative

end OnlineRTSP.Network
