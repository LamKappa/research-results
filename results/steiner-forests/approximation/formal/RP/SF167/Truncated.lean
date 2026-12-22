import RP.SF167.FiniteDesk
import RP.SF167.CappedImage
namespace Tempo.Joint
open Finset QCode
def integerBelow (k : ℕ) (q : ℚ) :=
  ((Finset.range k).filter (fun i : ℕ => (i:ℚ)+1 ≤ q)).card

theorem integer_eq {k n : ℕ} {q : ℚ} (hn : n≤k)
    (hq : (n:ℚ) ≤ q ∧ q < (n:ℚ)+1) : integerBelow k q=n := by
  have he : (Finset.range k).filter (fun i : ℕ => (i:ℚ)+1≤q) = Finset.range n := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    constructor
    · intro h
      by_contra! e
      have hv : (n:ℚ) ≤ i := by exact_mod_cast e
      linarith only [h.2,hq.2,hv]
    intro h
    have hv : (i:ℚ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    exact ⟨h.trans_le hn,hv.trans hq.1⟩
  rw [integerBelow,he,card_range]


variable {I : Type} {m : I → Scale} {x : I → Word} {n : I → ℕ} {q : I → ℚ}

theorem Meter.integerBelow (h : Meter m x n) (hq : Ready m x q) :
    Ready m x (fun i => Joint.integerBelow (n i) (q i)) := by
  have ht : Ready m x (fun i => Finset.range (n i)) :=
    h.list.toSet.change fun _ => by ext;simp
  exact (ht.keep (fun i j => (j:ℚ)+1 ≤ q i) fun r _ ha _ =>
    (ha.coe.add (Ready.fixed _ _ 1)).ratLe (hq.via r)).card


open R67 R67.Auction
def trimLimit : ℕ := 10^27
theorem clipped (q : ℚ) :
    0 ≤ clip q ∧ clip q/tick ≤ (trimLimit:ℚ) := by
  refine ⟨le_max_left ..,(div_le_iff₀ posTick).mpr ?_⟩
  apply (max_le cap_pos.le (min_le_left ..)).trans
  norm_num [trimLimit,tick,ε,refundCap,massCap]
theorem truncated (q : ℚ) :
    ∃ n:ℕ,n≤trimLimit ∧ (n:ℚ)*tick=truncate (clip q) ∧
       integerBelow trimLimit (clip q/tick)=n := by
  let v := clip q/tick
  have h₀ := div_nonneg (clipped q).1 posTick.le
  have he := Nat.floor_le h₀
  have hv : ⌊v⌋₊≤trimLimit := by exact_mod_cast he.trans (clipped q).2
  exact ⟨_,hv,rfl,integer_eq hv ⟨he,Nat.lt_floor_add_one v⟩⟩
theorem Ready.trimValue (h : Ready m x q) :
    Ready m x (fun i => truncate (clip (q i))) := by
  have hc : Ready m x (fun i => clip (q i)) := (Ready.fixed m x 0).ratMax ((Ready.fixed m x massCap).ratMin h)
  have he := (Meter.fixed m x trimLimit).integerBelow (hc.div (Ready.fixed m x tick))
  apply (he.coe.mul (Ready.fixed _ _ tick)).change
  intro i
  obtain ⟨n,_,hp,hn⟩ := truncated (q i)
  exact (congrArg (fun n : ℕ => (n:ℚ)*tick) hn).trans hp
end Tempo.Joint
