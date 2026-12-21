import Word3.RankRepresentatives
import Word3.RankBinRam

/-! One B score is a sum over coordinate sets of reductions of
direct-address histograms indexed by compact bucket and packed type. -/

namespace Word3.Rank.BinData
open Finset Partition Terms Packed Word3.Ram

variable {A T : Type} {p d k N b s : ℕ} [Fact p.Prime] {x : A → Dig p d} {key : A → ℕ}
variable {a : Finset A} {tag : A → T}

def frequencies (a : Finset A) (x : A → Dig p d) (key : A → ℕ)
    (z : Frame d k) (e : ℕ) (t : Dig p k) :=
  (fiber (fiber a key e) (project z ∘ x) t).card

def score (p k : ℕ) [Fact p.Prime] (ts : Fin k → Dig p k) := detBit (bMatrix ts)
def width (p k : ℕ) := 2*p^k
def offset (v : Dig p k) := 2*pack v

def contribution (a : Finset A) (x : A → Dig p d) (key : A → ℕ) (N : ℕ)
    (z : Frame d k) := ∑ e ∈ range N, fromHistogram (frequencies a x key z e) (score p k)

theorem encoded_iff (u v : Dig p k) : pack u = pack v ↔ u=v :=
  ⟨fun h => by simpa only [unpack_pack] using congrArg (unpack p k) h, fun h => h ▸ rfl⟩

theorem frequency_key (a : Finset A) (x : A → Dig p d) (key : A → ℕ)
    (z : Frame d k) (e : ℕ) (t : Dig p k) :
    frequencies a x key z e t =
      freq a (joint (p^k) key (fun i => pack (project z (x i)))) (e*p^k+pack t) := by
  unfold frequencies freq
  congr 1
  ext i
  simp only [fiber,mem_filter]
  simp only [joint,Function.comp_apply]
  rw [joint_unique (pack_lt _) (pack_lt _),encoded_iff,and_assoc]

omit [Fact p.Prime] in
theorem frequency_le (a : Finset A) (x : A → Dig p d) (key : A → ℕ)
    (z : Frame d k) (e : ℕ) (t : Dig p k) : frequencies a x key z e t ≤ a.card :=
  (card_filter_le _ _).trans (card_filter_le _ _)

theorem bounded_grouping [DecidableEq A] [DecidableEq T]
    (hk : 0 < k) (hc : Codes a tag key N) (x : A → Dig p d) :
    bScore a x tag k = ∑ z : Frame d k, contribution a x key N z := by
  rw [← hc.bScore_eq x k,bScore]
  let i : Fin k := ⟨0,hk⟩
  have maps : ∀ u ∈ within a key k, key (u i) ∈ range N :=
    fun u hu => mem_range.mpr (hc.bound _ ((mem_within.mp hu).1 i))
  rw [← sum_fiberwise_of_maps_to (g := fun u => key (u i)) maps]
  unfold contribution
  rw [sum_comm (s := univ) (t := range N)]
  apply sum_congr rfl
  intro e _
  have h : (within a key k).filter (fun u => key (u i) = e) = Word3.Rank.tuples (fiber a key e) k := by
    ext u
    simp only [mem_filter,mem_within,mem_tuples,fiber]
    constructor
    · rintro ⟨⟨ht, hu⟩,h0⟩ j
      exact ⟨ht j, (hu j i).trans h0⟩
    · intro hu
      exact ⟨⟨fun j => (hu j).1,fun j l => (hu j).2.trans (hu l).2.symm⟩,(hu i).2⟩
  rw [h]
  simp only [minors,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => tuple_histogram (fiber a key e)
    (project z ∘ x) (score p k)

def bucketCode (p k : ℕ) [Fact p.Prime] : Code :=
  Terms.sweep offset (chosen (digitEnum p k) (score p k))

theorem score_bit (ts : Fin k → Dig p k) : score p k ts ≤ 1 := by
  unfold score detBit
  split <;> omega

theorem bins_of_stored {m : Store} (z : Frame d k) {R : ℕ → ℕ}
    (ht : stored m b (N*p^k) a (joint (p^k) key (fun i => pack (project z (x i)))) R)
    (ha : a.card ≤ N) (hb : 45 ≤ b) (hs : b + 2*(N*p^k) ≤ s)
    (m₁ : m 40 = b) (m₂ : m 37 = N) (m₃ : m 38 = width p k) (m₄ : m 39 = 1) :
    Bins m s b (width p k) N (N+1) offset (frequencies a x key z) := by
  refine ⟨m₁,m₂,m₃,m₄,hb,?_,fun e _ t => (frequency_le _ _ _ _ _ _).trans (by omega),?_,?_⟩
  · rw [width,Nat.mul_left_comm N]
    exact hs
  · intro t
    have := pack_lt t
    unfold offset width
    omega
  intro e he t
  rw [frequency_key, show b+e*width p k+offset t = slot b (e*p^k+pack t) by
    unfold offset width slot
    ring]
  exact (ht _ (joint_bound he (pack_lt t))).1

end Word3.Rank.BinData
