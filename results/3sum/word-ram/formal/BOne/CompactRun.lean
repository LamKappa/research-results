import BOne.ReadCost
import BOne.LinearTile
import BOne.Prefix

/-! Pay for prefix contraction on the true alphabet. In particular,
the ambient rank does not appear in the clock or span of this step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X A U : Type} [Fintype A] [Fintype U] {s : ℕ} {C : Context X}
   {a b : X → ℕ} (M : U → A → ℤ)
   {t : (x : X) → Fin (a x) → U}
   {v : (x : X) → (Fin (a x + b x) → A) → ℤ}

theorem cut_entry (ea : A ≃ Fin s) (hs : 0 < s)
    (w : Width C a) (z : Series C t) (h : Access C (fun x => a x+b x) v)
    {j : (x : X) → Fin (b x) → A} (g : Series C j) :
    Linear C (fun x => s^a x) (fun x => Tile.shorten M (t x) (v x) (j x)) := by
  let r := fun x (i : Fin (a x) → A) => v x (Fin.append i (j x)) * ∏ k, M (t x k) (i k)
  refine sum_grid (v:=r) ea hs w ?_
  intro Y E π e i hi
  have left := h e (fun y => Fin.append (i y) (j (π y)))
    (hi.append (g.pull e) (e.nat w.read))
  have right := product_map (w.pull e) ((z.pull e).pair hi) (Function.uncurry M)
  exact left.mul right

def cut (a b : X → ℕ) (t : (x : X) → Fin (a x) → U)
    (v : (x : X) → (Fin (a x + b x) → A) → ℤ)
    (x : X) (j : Fin (b x) → A) := Tile.shorten M (t x) (v x) j

theorem compact (ea : A ≃ Fin s) (hs : 0 < s) (w : Width C a) (l : Width C b)
    (z : Series C t) (h : Access C (fun x => a x+b x) v) :
    Made C ea b (fun x => s^b x) (fun x => s^(a x+b x)) (cut M a b t v) := by
  have compute : Eval C (fun x => s^b x) (fun x => s^a x) (grid ea (cut M a b t v)) := by
    intro Y E π e j hj
    exact cut_entry (b:=b ∘ π) M ea hs (w.pull e) (z.pull e) (h.pull e)
      (unpack ea hs (l.pull e) j hj)
  have r := Eval.made (v:=cut M a b t v) ea compute l
  refine ⟨r.large,r.word,r.code.factor 2 ?_⟩
  intro x
  rw [pow_add,Nat.mul_add,Nat.mul_one,two_mul,Nat.mul_comm (s^b x)]
  apply Nat.add_le_add_left
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hs)

variable {r : ℕ}
theorem compact_rank (A₀ : Kron.Mat r) (p : A ↪ Fin r) (ea : A ≃ Fin s)
    (hs : 0 < s) (w : Width C a) (l : Width C b)
    {u : (x : X) → Kron.Index r (a x)}
    (z : Series C (N:=a) u) (h : Access C (fun x => a x+b x) v) :
    Made C ea b (fun x => s^b x) (fun x => s^(a x+b x))
      (fun x => Prefix.compress A₀ p (u x) (v x)) := by
  have eq : (fun x => Prefix.compress A₀ p (u x) (v x)) =
      cut (fun i j => A₀ i (p j)) a b u v := by
    funext x j
    unfold Prefix.compress cut Tile.shorten
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq]
  exact compact _ ea hs w l z h

end BOne.Arrays
