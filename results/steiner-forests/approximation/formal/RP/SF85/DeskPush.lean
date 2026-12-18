import RP.SF85.DeskPrint
namespace R85.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}

variable {j : V → ℕ} {d₀ d₁ : Printed V E}


theorem step (hp : ∀ v, 0 ≤ p v) (hs : Spaced p L H k) (hn : H.Nonempty)
    (hd : Done g N p k L d₀) :
    Done g N p k (L ∪ H) (push g N p L H k d₀) := by
  rw [push]
  by_cases he : d₀.quotes=∅
  · rw [ite_eq_left he]
    obtain ⟨n,hN,d,⟨heq,hf⟩,hist,cover⟩ := hd.certified he
    let r := brief g N p L H k d₀
    have ht : r = check g N p (tempCost d H (peak p L) (2*(3*k)+1))
        (draft g N p L H d.toll d₀.file (2*(3*k)+1)) := by
      change _ = check g N p (draftPrices g N p L H d.toll _) _
      rw [heq];rfl
    have h1 := supports_draft hp hf hs.disj (2*(3*k)+1)
    have hq : Sound g N p r.quotes := by rw [ht];exact check_sound h1
    by_cases hex : r.quotes=∅
    · rw [ite_eq_left hex]
      have hu : ∃ u : Table g N p (L ∪ H), Tagged u r ∧
          u.toll=tempCost d H (peak p L) (2*(3*k)+1) := by
        rw [ht] at hex ⊢
        exact check_tag hp h1 hex
      obtain ⟨u,⟨hne,hu⟩,hue⟩ := hu
      have h' : extend g N p (L ∪ H) r = check g N p u.closedCost
          (closed g N p (L ∪ H) u.toll r.file) := by
        change _ = check g N p (finalPrice g N p (L ∪ H) u.toll) _
        rw [hne];rfl
      rw [h']
      have h2 := supports_closed hp hu
      refine ⟨check_sound h2,?_⟩
      intro hno
      obtain ⟨a,ha,ha'⟩ := check_tag hp h2 hno
      have sh : u.Short k := by
        intro x y S c h1 h2 h3
        rw [hue];exact small_case hp hs cover h1 h2 h3
      have hn' : n+1 ≤ (L ∪ H).card := by
        rw [card_union_of_disjoint hs.disj]
        exact Nat.add_le_add hN (card_pos.mpr hn)
      refine ⟨n+1,hn',a,ha,.step hist hn hs hue ha',?_⟩
      intro x y R c hr h
      obtain ⟨z,hz,h0⟩ := h.code
      have h1 := two_ports hs sh h0 (subset_insert y R) hr (mem_insert_self _ _)
      rw [ha']
      exact (final_chain hs sh h1 hr hp).trans (by unfold reduced; linarith only [hz])
    rw [ite_eq_right hex]
    exact ⟨hq,fun h => (hex h).elim⟩
  rw [ite_eq_right he]
  exact ⟨hd.honest,fun h => (he h).elim⟩

def print (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) :
    ℕ → Finset V → Printed V E
  | 0,_ => initial g N p
  | n+1,S =>
    if S=∅ then initial g N p else
      let L := below p S
      push g N p L (S \ L) k (print g N p k n L)

theorem print_spec (g : Net V E D) (N : Finset E)
    (hp : ∀ v, 0 ≤ p v) (h0 : Enough shifts k) (hs : Scale p S j)
    (hm : m < shifts) (hf : ∀ v ∈ S, j v % shifts ≠ m) (hn : S.card ≤ n) :
    Done g N p k S (print g N p k n S) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he]
    exact initial_ok _ _ hp k
  | succ n ih =>
    rw [print]
    split
    next h => rw [h];exact initial_ok _ _ hp k
    next h =>
      have h1 := strict hs.pos (nonempty_iff_ne_empty.mpr h)
      have h2 := ih (hs.sub h1.1) (fun v hv => hf v (h1.1 hv))
        (Nat.le_of_lt_succ ((card_lt_card h1).trans_le hn))
      have h3 := hs.sub (show S \ below p S ⊆ S from sdiff_subset)
      have h4 := band_spacing h0 h3 (indivisible hs.pos) (well_separated p S) hm
        (fun v hv => hf v (mem_sdiff.mp hv).1)
      have h5 := step hp h4 (sdiff_nonempty.mpr h1.2) h2
      rwa [union_sdiff_of_subset h1.1] at h5
end Desk
end
end R85.Net.Band

