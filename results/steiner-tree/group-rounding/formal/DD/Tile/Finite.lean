import DD.Tile.Twins
import DD.Tile.Stream
/-! Assembly only. Each private proof witness is checked by kernel
reduction. The public proposition is a real inequality, not the return
value of an external checker. -/
namespace DD.Tile
namespace Fan
open Signal
def Fact (a : Job) : Prop :=
  ∀ x : ℕ → ℝ, Orthant x → (page a).Live x → 0 ≤ (bill a).eval x
def Done (l : List Job) := ∀ a ∈ l, Fact a

def accepts (a : Job) (p : Chart) : Bool :=
  decide (0 < (bill a).form.factor) &&
    Fast.valid ((page a).convert (bill a)) (2^128-1) p
def many : List Job → List Chart → Bool
  | [],[] => true
  | a::l,c::t => accepts a c && many l t
  | _,_ => false

theorem approved {a : Job} {p : Chart} (ok : accepts a p) : Fact a := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro x hx live
  have fit := live.fits hx (bill a)
  have pay := Fast.sound fit fit.facts (p:=p) ok.2
  exact nonneg_of_mul_nonneg_right pay (by exact_mod_cast ok.1)

theorem covered {l : List Job} {t : List Chart} (ok : many l t) : Done l := by
  induction l generalizing t with
  | nil => simp [Done]
  | cons a l ih =>
    cases t with
    | nil => simp [many] at ok
    | cons c t =>
      rw [many,Bool.and_eq_true] at ok
      unfold Done
      rw [List.forall_mem_cons]
      exact ⟨approved ok.1,ih ok.2⟩

theorem join {l k : List Job} (a : Done l) (b : Done k) : Done (l++k) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a _) (b _)

theorem use {l : List Job} (a : Done l) (h : l = Job.pool) : Done Job.pool := h ▸ a

end Fan
end DD.Tile
