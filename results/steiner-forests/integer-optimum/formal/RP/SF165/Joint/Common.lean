import RP.SF165.Joint.Cuts
import RP.SF165.Joint.Tally
namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset Rate
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {i j : X} {k : Index}

namespace Market
variable {m : Market X} {A : Atlas} {z : Response X} {w : Key X → ℚ}
    {B : Finset (Key X)}


def Sound (m : Market X) (z : X → Index) : Prop :=
  ∀ i j, m.arc i j →
  let p := signal (m.miss i) (z i)
  let q := signal (m.miss j) (z j)
  (p.sendB = true → q.notify = true) ∧ p.allow ≤ q.hazard

def strategy (m : Market X) (w : Key X → ℚ) (t : ℚ) (i : X) :=
  pick (m.belief w (i,false)) (m.belief w (i,true)) t

theorem sound (hm : m.OK) (w : Key X → ℚ) (t : ℚ) :
    m.Sound (m.strategy w t) := by
  let l := fun i => m.belief w (i,false)
  let r := fun i => m.belief w (i,true)
  have ht (i : X) : rounded (l i) t ≤ rounded (r i) t ∧ rounded (r i) t ≤ 4 := by
    obtain ⟨ha,hb,hc⟩ := probabilities hm w i
    exact ⟨ordered ha hb hc t,four (ha.trans hb) hc t⟩
  have hs (i : X) := signal_lookup (m.miss i) _ _ (ht i).1 (ht i).2
  intro i j h
  have hle : rounded (l i) t ≤ rounded (r j) t :=
    ordered (probabilities hm w i).1 (related h w) (probabilities hm w j).2.2 t
  change ((signal (m.miss i) (index (rounded (l i) t) (rounded (r i) t))).sendB = true →
        (signal (m.miss j) (index (rounded (l j) t) (rounded (r j) t))).notify = true) ∧
      (signal (m.miss i) (index (rounded (l i) t) (rounded (r i) t))).allow ≤
        (signal (m.miss j) (index (rounded (l j) t) (rounded (r j) t))).hazard
  rw [(hs i).2.2.1,(hs j).2.2.2,(hs i).1,(hs j).2.1]
  constructor
  · simp only [bne_iff_ne]
    omega
  · split
    · rw [← (hs j).2.1]
      exact (signal_bounds _ _).1.trans (signal_bounds _ _).2.1
    · exact fee_mono ⟨_,Nat.lt_succ_of_le (hle.trans (ht j).2)⟩
        ⟨_,Nat.lt_succ_of_le (ht j).2⟩ hle

/-- Linear inequalities valid for every simultaneous threshold action hold
for the public mixture. The same threshold is used on every row. -/
theorem common (hm : m.OK) (w : Key X → ℚ) (f : X → Index → ℚ) {b : ℚ}
    (good : ∀ z,m.Sound z → (∑ i,f i (z i)) ≤ b) :
    (∑ i,mean (m.answer w) i (f i)) ≤ b := by
  let points : Key X → ℚ := fun x => fraction (m.belief w x)
  let H := univ.image points
  have hn : ∀ x ∈ H, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact fraction_ok (scan_bounds ..).1 (scan_bounds ..).2
  obtain ⟨d,hd⟩ := layering H hn
  have hh (u) : points u ∈ insert 1 H :=
    mem_insert_of_mem (mem_image.mpr ⟨u,mem_univ _,rfl⟩)
  have he (i) : mean (m.answer w) i (f i) =
      ∑ t ∈ insert 1 H,d t * f i (m.strategy w t i) :=
    (layer_pick hd (p:=m.belief w (i,false)) (q:=m.belief w (i,true))
      (hh _) (hh _) _).symm
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ insert 1 H,d t * b := by
      apply sum_le_sum
      intro t ht
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (good _ (sound hm w t)) (hd.nn t ht)
    _ = b := by rw [← sum_mul,hd.full,one_mul]

end Market
end
end R65.Smooth
