import RP.SF167.FiniteReach
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}

variable {x y : V} {vs xs : List V}

theorem reachable [Fintype V] (hvs : ∀ v, v ∈ vs) (es : List E) (x y : V) :
    seen g.ends vs es x y = true ↔ g.walk es.toFinset x y := by
  unfold seen
  rw [decide_eq_true_eq]
  constructor
  · have hh (n) : ∀ v ∈ flood g.ends vs es [x] n, g.walk es.toFinset x v := by
      induction n with
      | zero =>
        intro v hv
        obtain rfl := List.mem_singleton.mp hv
        exact g.walk_self _ _
      | succ n ih => exact sound_step hvs ih
    exact hh vs.length y
  intro hw
  have he : vs.toFinset=univ := eq_univ_iff_forall.mpr
    (fun v => List.mem_toFinset.mpr (hvs v))
  have hcard := List.toFinset_card_le vs
  rw [he,card_univ] at hcard
  have hc := (fills (g:=g) hvs es [x] vs.length).resolve_right (by
    intro hn
    have hi := hn.trans (card_le_univ _)
    have h0 : 0 < ([x].toFinset).card := card_pos.mpr ⟨x,by simp⟩
    omega)
  have hx := flood_has g.ends hvs es (List.mem_singleton_self x) vs.length
  exact List.mem_toFinset.mp ((Net.tagged.mp (g.walk_const hw hc)).mp
    (List.mem_toFinset.mpr hx))

end R67.ForestDP
