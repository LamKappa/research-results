import RP.SF167.FloydSpec
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


inductive Simple (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :
    V → V → Finset V → ℚ → Prop
  | stay (x : V) : Simple g N q x x {x} 0
  | leg {x y w : V} {S : Finset V} {a : ℚ} (route : g.walk N x y) (fresh : x ∉ S)
      (tail : Simple g N q y w S a) : Simple g N q x w (insert x S) (q x y + a)

theorem Simple.suffix (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y)
    (h : Simple g N q x y S c) (hv : v ∈ S) :
    ∃ T ⊆ S, ∃ a ≤ c, Simple g N q v y T a := by
  induction h with
  | stay x =>
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,Subset.refl _,_,le_rfl,.stay _⟩
  | @leg x z y S a hw hn ht ih =>
    rcases mem_insert.mp hv with rfl|hh
    · exact ⟨_,Subset.refl _,_,le_rfl,.leg hw hn ht⟩
    obtain ⟨T,hT,b,hb,h⟩ := ih hh
    exact ⟨_,hT.trans (subset_insert _ _),_,hb.trans (le_add_of_nonneg_left (h0 _ _ hw)),h⟩

theorem Trip.prepend (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y)
    (h : Trip g N q x y c) (hk : Simple g N q y v S b) :
    ∃ T a, a ≤ c+b ∧ Simple g N q x v T a := by
  induction h generalizing S b with
  | stay _ => exact ⟨_,_,by simp,hk⟩
  | @go x y hw =>
    by_cases hx : x ∈ S
    · obtain ⟨T,_,a,ha,h⟩ := hk.suffix h0 hx
      exact ⟨_,_,ha.trans (le_add_of_nonneg_left (h0 _ _ hw)),h⟩
    exact ⟨_,_,le_rfl,.leg hw hx hk⟩
  | thenGo h1 h2 ih ik =>
    obtain ⟨T,a,ha,he⟩ := ik hk
    obtain ⟨R,z,hz,hf⟩ := ih he
    exact ⟨_,_,by linarith only [ha,hz],hf⟩

end Band
end
end R67.Net
