import DD.Bounds
/-! §4.2. Route rebates are certified directly on the joint three-price
recursion. No relocation of a payment from a previous solution is needed. -/
namespace DD
open KSum Finset
noncomputable section

def reduced (w b h : ℝ) : ℝ := w - min w (max 0 (b-h))

theorem reduced_nonneg (w b h : ℝ) : 0 ≤ reduced w b h := sub_nonneg.mpr (min_le_left ..)
theorem reduced_le {w : ℝ} (hw : 0 ≤ w) (b h : ℝ) : reduced w b h ≤ w :=
  sub_le_self _ (le_min hw (le_max_left ..))

namespace Port
theorem activated {a b : Port} {R : ℝ} (ha : R ≤ a.c) (hb : b.lawful)
    (hs : (a.join b).s ≤ R) : (a.join b).wait = 0 := by
  have le : (a.join b).s ≤ a.c + b.c :=
    (hs.trans ha).trans (le_add_of_nonneg_right hb.c0)
  change (a.join b).s - min (a.c+b.c) (a.join b).s = 0
  rw [min_eq_right le,sub_self]

theorem shortened {a b : Port} (ha : a.lawful) (hb : b.lawful)
    {w m H : ℝ} (hw : 0 ≤ w) (hm : m ≤ a.total)
    (stop : H < m → b.total ≤ H ∨ ((a.edge w).join b).wait = 0) :
    ((a.edge w).join b).wait ≤ a.wait + reduced w m H := by
  by_cases h : H < m
  · rcases stop h with le|eq
    · rw [join_wait]
      apply max_le
      · exact add_nonneg ha.w0 (reduced_nonneg ..)
      have t := min_le_right (a.edge w).total b.total
      have u : a.premium - w ≤ (a.edge w).premium := by
        rw [edge_premium]; exact le_max_right ..
      have r : reduced w m H ≥ w - (m-H) := by
        unfold reduced
        rw [max_eq_right (sub_nonneg.mpr h.le)]
        exact sub_le_sub_left (min_le_right ..) _
      linarith only [le,hm,t,u,r,hb.p0,relation a]
    · rw [eq]
      exact add_nonneg ha.w0 (reduced_nonneg ..)
  · have e : reduced w m H = w := by
      rw [reduced,max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),min_eq_right hw,sub_zero]
    rw [e, ← edge_wait]
    exact wait_left _ _ (ha.edge hw) hb
end Port

namespace Twig
variable {V : Type}

/-- Least actual pendant edge length. The parameter gives the incoming
edge only in the case that the branch is a single leaf. -/
def floorLeaf : BTree V → ℝ → ℝ
  | .tip _, w => w
  | .fork _ i a j b, _ => min (floorLeaf i a) (floorLeaf j b)

theorem floor_near (t : BTree V) (ht : t.Nonneg) {w : ℝ} (hw : 0 ≤ w) :
    floorLeaf t w ≤ w + t.near := by
  induction t generalizing w with
  | tip v => simp [floorLeaf,BTree.near]
  | fork v i a j b l r =>
    obtain ⟨hi,ha,hj,hb⟩ := ht
    exact (min_le_min (l hi ha) (r hj hb)).trans (le_add_of_nonneg_left hw)

def Inner : BTree V → Prop
  | .tip _ => False
  | .fork .. => True

theorem inner_near {t : BTree V} (hi : Inner t) (ht : t.Nonneg) (w : ℝ) :
    floorLeaf t w ≤ t.near := by
  cases t with
  | tip v => exact False.elim hi
  | fork v i a j b =>
    obtain ⟨hl,ha,hr,hb⟩ := ht
    exact min_le_min (floor_near _ hl ha) (floor_near _ hr hb)

variable [DecidableEq V] {t : BTree V} {R w : ℝ} {U : Finset V}
theorem floor_total (hr : 0 ≤ R) (ht : t.Nonneg) (hw : 0 ≤ w) :
    floorLeaf t w ≤ ((table R U t).edge w).total := by
  induction t generalizing w with
  | tip v =>
    rw [floorLeaf,Port.edge_total]
    exact le_max_of_le_left (le_add_of_nonneg_left (lawful hr ht).w0)
  | fork v i a j b l r =>
    obtain ⟨hi,ha,hj,hb⟩ := ht
    rw [floorLeaf,Port.edge_total,table,Port.join_total]
    exact le_max_of_le_right (min_le_min (l hi ha) (r hj hb))

theorem inner_total (hr : 0 ≤ R) (hi : Inner t) (ht : t.Nonneg) (w : ℝ) :
    floorLeaf t w ≤ (table R U t).total := by
  cases t with
  | tip v => exact False.elim hi
  | fork v i a j b =>
    obtain ⟨hl,ha,hr',hb⟩ := ht
    rw [table,Port.join_total,floorLeaf]
    exact min_le_min (floor_total hr hl ha) (floor_total hr hr' hb)

end Twig
end
end DD
