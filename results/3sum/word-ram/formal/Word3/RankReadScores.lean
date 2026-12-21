import Word3.RankGrouping
import Word3.RankScan

/-!
Interfaces for exact score evaluation. A uses occupied buckets only.
B uses a bounded projection-type histogram. C uses the same weighted
per-cell sum as the readout, with one-bit indicators on the two sources.
-/

namespace Word3.Rank
open Finset

variable {A T : Type} {p d k h l : ℕ} [hp : Fact p.Prime]

def collisionHistogram [DecidableEq T] (s : Finset A) (tag : A → T) : ℕ :=
  ∑ t ∈ s.image tag, (fiber s tag t).card * ((fiber s tag t).card-1)

theorem aScore_histogram [DecidableEq A] [DecidableEq T] (s : Finset A) (tag : A → T) :
    aScore s tag = collisionHistogram s tag := by
  unfold aScore collisions collisionHistogram
  rw [card_filter,sum_product]
  calc
    _ = ∑ i ∈ s, ((fiber s tag (tag i)).card - 1) := by
      apply sum_congr rfl
      intro i hi
      have h : i ∈ fiber s tag (tag i) := mem_filter.mpr ⟨hi,rfl⟩
      rw [← card_erase_of_mem h,← card_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_erase,fiber]
      exact ⟨fun h => ⟨h.2.1.symm,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1.symm,h.2.2.symm⟩⟩
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' (s := s) (t := s.image tag) (g := tag)
        (fun _ hi => mem_image_of_mem _ hi) (fun t => (fiber s tag t).card - 1)]
      exact sum_congr rfl fun _ _ => sum_const_nat fun _ _ => rfl

def bHistogram [Fintype T] [DecidableEq T] (s : Finset A) (x : A → Dig p d)
    (tag : A → T) (k : ℕ) : ℕ :=
  ∑ e : T, ∑ z : Frame d k, fromHistogram
    (fun t => (fiber (fiber s tag e) (project z ∘ x) t).card)
    (fun ts : Fin k → Dig p k => detBit (bMatrix ts))

theorem bScore_histogram [Fintype T] [DecidableEq T] (s : Finset A) (x : A → Dig p d)
    (tag : A → T) (hk : 0 < k) : bScore s x tag k = bHistogram s x tag k :=
  bScore_grouped _ _ _ hk

namespace Data
variable (D : Data A p d) (P : Plan p d h l)

def selectedCell (c : A) (e : Dig p h) :=
  fiber (D.records P c) (P.high ∘ first D.x) e

theorem mem_selectedCell {c : A} {e : Dig p h} {r : A × A} :
    r ∈ D.selectedCell P c e ↔
    r.1 ∈ D.left ∧ r.2 ∈ D.right ∧ P.high (D.x r.1) = e ∧
      P.high (D.y r.2) = P.high (D.z c) - e ∧
      P.low (D.x r.1) + P.low (D.y r.2) = P.low (D.z c) := by
  rw [selectedCell,fiber,mem_filter,records,mem_kept,residual,map_sub,map_add,sub_eq_zero]
  rw [Prod.ext_iff]
  change (((r.1 ∈ D.left ∧ r.2 ∈ D.right) ∧ P.high (D.x r.1) + P.high (D.y r.2) = P.high (D.z c) ∧
    P.low (D.x r.1) + P.low (D.y r.2) = P.low (D.z c)) ∧ P.high (D.x r.1) = e) ↔ _
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,he,hl⟩,hx⟩
    exact ⟨ha,hb,hx,eq_sub_iff_add_eq.mpr (by rw [← hx,add_comm]; exact he),hl⟩
  · rintro ⟨ha,hb,hx,he,hl⟩
    exact ⟨⟨⟨ha,hb⟩,by rw [hx,add_comm]; exact eq_sub_iff_add_eq.mp he,hl⟩,hx⟩

def weighted (c : A) (e : Dig p h) (f g : A → ℤ) :=
  ∑ r ∈ D.selectedCell P c e, f r.1 * g r.2

def indicator (x : A → Dig p d) (z : Frame d (k+k)) (t : Dig p (k+k)) (i : A) : ℤ :=
  if project z (x i) = t then 1 else 0

abbrev Histogram (A : Type) (p d k h : ℕ) :=
  A → Dig p h → Frame d (k+k) → PairType p k → ℕ

def pairHistogram (k : ℕ) : Histogram A p d k h := fun c e z t =>
  (fiber (D.selectedCell P c e) (pairCode D.x D.y z) t).card

theorem pairHistogram_indicator (c : A) (e : Dig p h) (z : Frame d (k+k)) (t : PairType p k) :
    (D.pairHistogram P k c e z t : ℤ) =
      D.weighted P c e (indicator D.x z t.1) (indicator D.y z t.2) := by
  unfold pairHistogram weighted
  rw [pair_count_indicators,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by simp [indicator]

def assemble (hist : Histogram A p d k h) : ℕ :=
  ∑ c ∈ D.target, ∑ e : Dig p h, ∑ z : Frame d (k+k),
    fromHistogram (hist c e z) (fun ts => detBit (cMatrix (project z (D.z c)) ts))

theorem assemble_eq_cert (hk : 0 < k) :
    D.assemble (D.pairHistogram P k) = D.cert P k :=
  sum_congr rfl fun _ _ => (cTarget_grouped _ _ _ _ _ hk).symm

theorem assemble_of_readout {hist : Histogram A p d k h} (hk : 0 < k)
    (read : ∀ c ∈ D.target, ∀ e z t, (hist c e z t : ℤ) =
      D.weighted P c e (indicator D.x z t.1) (indicator D.y z t.2)) :
    D.assemble hist = D.cert P k := by
  rw [← D.assemble_eq_cert P hk]
  apply sum_congr rfl
  intro c hc
  have he : hist c = D.pairHistogram P k c := by
    funext e z t
    exact Int.ofNat_inj.mp ((read c hc e z t).trans (D.pairHistogram_indicator P c e z t).symm)
  rw [he]

/-- Before there are low rows a single pair histogram is a product of
two ordinary histograms, with one requested high key on each side. -/
theorem high_histogram (Q : Plan p d h 0) (c : A) (e : Dig p h) (z : Frame d (k+k))
    (t : PairType p k) :
    D.pairHistogram Q k c e z t =
      (fiber (fiber D.left (Q.high ∘ D.x) e) (project z ∘ D.x) t.1).card *
      (fiber (fiber D.right (Q.high ∘ D.y) (Q.high (D.z c) - e)) (project z ∘ D.y) t.2).card := by
  unfold pairHistogram
  rw [← card_product]
  congr 1
  ext r
  have hlow : Q.low (D.x r.1) + Q.low (D.y r.2) = Q.low (D.z c) := Subsingleton.elim _ _
  simp only [fiber,mem_filter,mem_product,D.mem_selectedCell Q,pairCode,Prod.ext_iff,
    Function.comp_apply,hlow]
  tauto

end Data
end Word3.Rank
