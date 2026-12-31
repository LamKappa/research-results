import RP.SF167.TracePair
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


variable (hc : ActualClock g P F h Y T)
include hc in
theorem each [Nonempty V] (J : Finset V) : ∃ p, Span g P F T J p := by
  let A := T.filter fun r => atMost g P F r J 3
  rcases A.eq_empty_or_nonempty with he|hn
  · have hem (r) (hr : r ∈ T) (h : atMost g P F r J 3) : False := by
      have hv : r ∈ A := mem_filter.mpr ⟨hr,h⟩
      rw [he] at hv;contradiction
    refine ⟨fun _ _ => Classical.arbitrary V,fun _ =>
      ⟨fun _ hr h => (hem _ hr h).elim,fun _ _ _ _ _ => rfl⟩,?_⟩
    intro r hr U hu hh
    exact (hem r hr ⟨card_pos.mpr ⟨U,hu⟩,hh⟩).elim
  obtain ⟨r,hr,hm⟩ := exists_min_image A finish hn
  obtain ⟨z,hz,hx⟩ := exists_max_image A finish hn
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact draw hc hr hr' (fun _ h e => hm _ (mem_filter.mpr ⟨h,e⟩))
    hz hz' (fun _ h e => hx _ (mem_filter.mpr ⟨h,e⟩))

abbrev Tour (V : Type) := Finset V → Bool → V

structure Pack (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) where
  samples : Finset V → Bool → Bool → V
  sound : ∀ J,Span g P F T J (samples J)
include hc in
theorem coordinated [Nonempty V] : Nonempty (Pack g P F T) := by
  choose p hp using each hc
  exact ⟨⟨p,hp⟩⟩

variable {p : Tour V} {n : ℕ} {b₁ b₂ b₃ : Bool}

def traces (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Tour V) :=
  ∀ J,follows g P F T J (p J)

def Pack.drawn (w : Pack g P F T) (f : Finset V → Bool) : Tour V := fun J => w.samples J (f J)
theorem Pack.ready (w : Pack g P F T) (f : Finset V → Bool) :
    traces g P F T (w.drawn f) := fun J => (w.sound J).1 _

def raw (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Tour V) (n : ℕ)
    (t : ℚ) : Paired (Finset V) := fun J i K j =>
  J≠K ∧ ∃ r ∈ T,r.finish=t ∧ atMost g P F r J n ∧ atMost g P F r K n ∧
    ∃ U ∈ g.active r.old,owners g P F (word g U)={J,K} ∧
      post g r (p J i)=U ∧ post g r (p K j)=U

def carry (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Tour V) (n : ℕ)
    (t : ℚ) : Paired (Finset V) := fun J i K j =>
  ∀ r ∈ T,t < r.finish → count g P F r J ≤ n ∧ count g P F r K ≤ n ∧
      post g r (p J i)=post g r (p K j)

theorem flip (h : raw g P F T p n t J b₁ J' b₂) : raw g P F T p n t J' b₂ J b₁ := by
  obtain ⟨hn,r,hr,he,h₁,h₂,U,hu,hm,h₃,h₄⟩ := h
  exact ⟨Ne.symm hn,r,hr,he,h₂,h₁,U,hu,hm.trans (pair_comm ..),h₄,h₃⟩

include hc

theorem open_at (h : raw g P F T p n t J b₁ J' b₂) : 0<t ∧ t ≤ age g P F T J := by
  obtain ⟨_,r,hr,rfl,h₁,_⟩ := h
  exact ⟨(hc.origin _ hr).1.trans_lt r.positive,owner_age hc hr h₁.1⟩

theorem retains (h : raw g P F T p n t J b₁ J' b₂) (hq : q ∈ T) (ht : t ≤ q.finish) :
    count g P F q J ≤ n ∧ count g P F q J' ≤ n ∧ post g q (p J b₁)=post g q (p J' b₂) := by
  obtain ⟨_,r,hr,rfl,h₁,h₂,U,_,_,h₃,h₄⟩ := h
  have he := (hc.nested hr hq ht).1
  exact ⟨(count_mono he).trans h₁.2,(count_mono he).trans h₂.2,keep he (h₃.trans h₄.symm)⟩

omit hc in
theorem through (hp : traces g P F T p)
    {L : Finset V} {b₄ : Bool}
    (ht : age g P F T J ≤ t) (hl : carry g P F T p n t J' b₂ J b₁)
    (hr : carry g P F T p n t J b₃ L b₄) : carry g P F T p n t J' b₂ L b₄ := by
  intro q hq h₀
  obtain ⟨h₁,_,h₂⟩ := hl q hq h₀
  obtain ⟨_,h₃,h₄⟩ := hr q hq h₀
  exact ⟨h₁,h₃,h₂.trans (((hp J).2 q hq (ht.trans_lt h₀) _ _).trans h₄)⟩
end Tracks
end Season
end Era
end
end R67
