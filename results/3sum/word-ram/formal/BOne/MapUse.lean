import BOne.MapReads
import BOne.ScatterGuard

/-! Build a fresh sparse table above the accumulator, call an
arbitrary consumer and discard the table. The source array need not
have been materialized beforehand. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

variable {M : X → ℕ} {f : (x : X) → Fin (M x) → ℤ}

theorem Input.use (a : Input C d k v) (s : NatFast C S) (n : NatFast C M)
    (go : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Lookup E (fun y => total (k (π y)) (v (π y))) →
      Adds E (S ∘ π) (T ∘ π) (M:=M ∘ π) (fun y => f (π y))) :
    Adds C (fun x => S x+room N d x) (fun x => N x+T x) f := by
  refine ⟨(go (forget C (fun _ => 0) d k v) (a.read_all (.const C 0))).word,?_⟩
  intro Y E π e b hb h old sm
  let span := band (M ∘ π) (S ∘ π)
  let bandTop := fun y => b y+span y
  let low := holding E b old
  let k' := fun y => k (π y)
  let v' := fun y => v (π y)
  let high := memory E bandTop (d ∘ π) (N:=N ∘ π) k' v'
  have start := Arrays.forget E b old
  have slot : NatFast E bandTop := hb.add ((e.nat n).add (e.nat s))
  have part : Fill.Free E b span := sub h (fun _ => le_rfl) fun y =>
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right ..) _) _
  have gap : Fill.Free E bandTop (room (N ∘ π) (d ∘ π)) := by
    refine sub h (fun _ => Nat.le_add_right ..) ?_
    intro y
    dsimp only [bandTop,span,band,Function.comp_apply,room]
    simp only [Nat.add_assoc,le_refl]
  have open_map : Fill.Free low bandTop (room (N ∘ π) (d ∘ π)) :=
    keep_free old gap fun _ => .inr (Nat.add_le_add_left (Nat.le_add_right ..) _)
  have first := ((a.pull e).pull start).build (start.nat slot) open_map
  have link := forget E bandTop (d ∘ π) (N:=N ∘ π) k' v'
  have later := go (e.chain link) ((a.pull e).read_all slot)
  have open_low : Fill.Free high b span := free part fun _ => le_rfl
  have out := later.run high.self (link.nat hb) open_low old (sm.pull link)
  refine first.seq out (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro y D m t _ r
    obtain ⟨left,right⟩ := gap.place r.1.1
    exact ⟨⟨r.1.1,left,right,r.2.2⟩,r.1.2⟩
  · intro y D m t z _ u w
    refine ⟨w.1.1,?_,w.2.2⟩
    intro i lo hi
    have h₁ : i < b y ∨ bandTop y ≤ i := hi.imp_right fun v =>
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right ..) _) _).trans v
    have h₂ : i < bandTop y ∨ bandTop y+room (N ∘ π) (d ∘ π) y ≤ i := by
      rcases hi with l|r
      · exact .inl (l.trans_le (Nat.le_add_right ..))
      · right
        dsimp only [bandTop,span,band,Function.comp_apply,room] at r ⊢
        simpa only [Nat.add_assoc] using r
    exact (w.2.1 i lo h₁).trans (u.2.1 i lo h₂)

end BOne.Dict
