import RP.SF167.Fundamental
import RP.SF167.FiniteRows
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}


def neighbor (u v : V) (es : List E) :=
  es.any fun e => decide (ends e=(u,v) ∨ ends e=(v,u))

def expand (vs : List V) (es : List E) (xs : List V) :=
  vs.filter fun v => decide (v ∈ xs) || xs.any (fun u => neighbor ends u v es)

def flood (vs : List V) (es : List E) (xs : List V) : ℕ → List V
  | 0 => xs
  | k+1 => expand ends vs es (flood vs es xs k)

def seen (vs : List V) (es : List E) (x y : V) : Bool :=
  decide (y ∈ flood ends vs es [x] vs.length)

variable {x y : V} {vs xs : List V}

omit [DecidableEq E] in
theorem expand_eq (hvs : ∀ v, v ∈ vs) :
    x ∈ expand ends vs es xs ↔ x ∈ xs ∨
      ∃ u ∈ xs, ∃ e ∈ es, ends e = (u,x) ∨ ends e = (x,u) := by
  simp [expand,neighbor,hvs,List.any_eq_true]

omit [DecidableEq E] in
theorem move_in (hvs : ∀ v, v ∈ vs) (es : List E) {xs : List V} (hx : x ∈ xs) :
    x ∈ expand ends vs es xs := (expand_eq ends hvs).mpr (.inl hx)

theorem sound_step (hvs : ∀ v, v ∈ vs)
    (hs : ∀ v ∈ xs, g.walk es.toFinset x v) :
    ∀ v ∈ expand g.ends vs es xs, g.walk es.toFinset x v := by
  intro v hv
  rcases (expand_eq g.ends hvs).mp hv with h|⟨u,hu,e,he,h⟩
  · exact hs v h
  have hw := g.walk_edge (List.mem_toFinset.mpr he)
  exact g.walk_trans (hs u hu) (by
    rcases h with h|h
    · simpa [h] using hw
    simpa [h] using g.walk_symm hw)

def saturated (g : Net V E D) (es : List E) (xs : List V) :=
  g.closed es.toFinset (Net.tag xs.toFinset)

theorem closed_expand (hvs : ∀ v, v ∈ vs) (hc : saturated g es xs) :
    (expand g.ends vs es xs).toFinset = xs.toFinset := by
  ext v
  rw [List.mem_toFinset,List.mem_toFinset]
  refine ⟨?_,move_in _ hvs es⟩
  intro hv
  rcases (expand_eq g.ends hvs).mp hv with h|⟨u,hu,e,he,h⟩
  · exact h
  have h1 := Net.tagged.mp (hc e (List.mem_toFinset.mpr he))
  rcases h with h|h <;> simp only [h,List.mem_toFinset] at h1
  · exact h1.mp hu
  exact h1.mpr hu

theorem fixed (hvs : ∀ v, v ∈ vs)
    (he : (expand g.ends vs es xs).toFinset ⊆ xs.toFinset) :
    saturated g es xs := by
  intro i hi
  apply Net.tagged.mpr
  have hx {v w} (hh : g.ends i = (v,w) ∨ g.ends i = (w,v))
      (hv : v ∈ xs.toFinset) : w ∈ xs.toFinset :=
    he (List.mem_toFinset.mpr ((expand_eq _ hvs).mpr
      (.inr ⟨v,List.mem_toFinset.mp hv,i,List.mem_toFinset.mp hi,hh⟩)))
  exact ⟨hx (.inl rfl),hx (.inr rfl)⟩

omit [DecidableEq E] in
theorem flood_has (hvs : ∀ v, v ∈ vs) (es : List E)
    (hx : x ∈ xs) (n : ℕ) : x ∈ flood ends vs es xs n := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact move_in ends hvs es ih

theorem fills (hvs : ∀ v, v ∈ vs) (es : List E) (xs : List V) (n : ℕ) :
    saturated g es (flood g.ends vs es xs n) ∨
    xs.toFinset.card+n ≤ (flood g.ends vs es xs n).toFinset.card := by
  induction n with
  | zero => exact .inr le_rfl
  | succ n ih =>
    let Y := flood g.ends vs es xs n
    have hl : Y.toFinset ⊆ (expand g.ends vs es Y).toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr (move_in _ hvs _ (List.mem_toFinset.mp hv))
    by_cases hc : saturated g es Y
    · left
      rw [flood]
      unfold saturated
      rw [closed_expand hvs hc]
      exact hc
    right
    have hn := card_lt_card (show Y.toFinset ⊂ (expand g.ends vs es Y).toFinset from
      ⟨hl,fun h => hc (fixed hvs h)⟩)
    rw [flood,Nat.add_succ]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left hc) hn)
end R67.ForestDP
