import Candidate.ReachBits
namespace OnlineRTSP.Branch
open Network Bit
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}

variable {m : Nat} {p : State V} {t : Trail V}

def taken (e : Edge V) (a : Cut V) := if entering a.1 e then a.2.2 else 0
def residual (w : Edge V → Rat) (t : Trail V) (e : Edge V) :=
  w e - sumOn t (taken e)

def commonUnit (w : Edge V → Rat) (vs : List V) := Flow.common w (complete vs)

def ShortTrace [Codec V] (vs : List V) (w : Edge V → Rat) (v : Cut V) :=
  v.1.length ≤ vs.length ∧ v.2.1.length ≤ (complete vs).length ∧
    width v.2.2 ≤ width (sumOn (complete vs) w)+2*digits (commonUnit w vs)

structure StoredState [Codec V] (vs : List V) (w : Edge V → Rat) (n : Nat) (p : State V) : Prop where
  exactData : p.1=residual w p.2
  precision : ∀ e, Within vs e → Geo.Grid (commonUnit w vs) (p.1 e)
  steps : p.2.length ≤ n
  room : ∀ a ∈ p.2, ShortTrace vs w a

omit [DecidableEq V] in
theorem point_le (cost : Nonnegative vs w) (m : Within vs e) :
    w e ≤ sumOn (complete vs) w := by
  have h : Local vs (complete vs) := fun _ q => in_complete.mp q
  have j : [e].Sublist (complete vs) := List.singleton_sublist.mpr (in_complete.mpr m)
  have t := subgraph_cost cost h j
  change w e+0 ≤ _ at t;grind

variable [Codec V]
theorem StoredState.start (w : Edge V → Rat) (vs : List V) : StoredState vs w 0 (w,[]) := by
  constructor
  · funext e;change w e=w e-0;grind
  · exact fun _ m => Flow.scaled_entry w (in_complete.mpr m)
  · exact Nat.le_refl _
  · intro _ e;contradiction

theorem StoredState.record (h : StoredState vs w m p) (base : Nonnegative vs w)
    (c : Charged vs roots w p) (took : Opened vs roots u p.1 q) (cap : u.length ≤ vs.length) :
    StoredState vs w (m+1) (deduct p.1 u q,(u,freeArcs vs p.1,q)::p.2) := by
  obtain ⟨e,hit,eq⟩ := took.exactFee
  have i := (cut_iff.mp hit).1
  have fee := h.precision _ i
  rw [eq] at fee
  constructor
  · funext x
    change deduct p.1 u q x=w x-((if entering u x then q else 0)+sumOn p.2 (taken x))
    have val : p.1 x=w x-sumOn p.2 (taken x) := congrFun h.exactData x
    unfold deduct;split <;> grind
  · intro f loc
    have z := h.precision _ loc
    dsimp only;unfold deduct;split
    · exact z.sub fee
    · exact z
  · exact Nat.succ_le_succ h.steps
  · intro a m;rcases List.mem_cons.mp m with rfl|z
    · refine ⟨cap,List.length_filter_le ..,?_⟩
      have lim : q ≤ sumOn (complete vs) w := eq ▸ Rat.le_trans (c.reduction e i) (point_le base i)
      exact fee.size (Flow.common_positive ..) (Rat.le_of_lt took.pos) lim
    · exact h.room a z

theorem storage (sub : roots ⊆ vs) (m : o ∈ roots) (cost : Nonnegative vs w) (k : Nat) :
    StoredState vs w k (reduce vs roots o w k) := by
  induction k with
  | zero => exact StoredState.start ..
  | succ k ih =>
    rw [reduce,single]
    dsimp only
    split
    · exact ⟨ih.exactData,ih.precision,Nat.le_succ_of_le ih.steps,ih.room⟩
    · rename_i q
      have law := (reduction sub m cost k).1
      have opened := fee sub m law.sign
        (find_block (free_local _ _) (Bool.eq_false_iff.mpr q) o)
      exact ih.record cost law opened (List.length_filter_le ..)
end OnlineRTSP.Branch
