import RP.SF167.MultiTape
import RP.SF167.MultiDecode
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {l r : List (Note I)} {d : Note I}


def depthKey : List (Note I) → ℕ
  | [] => 0
  | d::l => (if d.keys.Nonempty then 1 else 0) + depthKey l

def Window (m : ℕ) (l : List (Note I)) :=
  ∀ P d M e R, l = P ++ d::(M ++ e::R) → ¬Disjoint d.keys e.keys → m ≤ depthKey M

def Surcharge (t : ℚ) (l : List (Note I)) :=
  ∀ d ∈ l, 0 ≤ d.price ∧ (d.keys.Nonempty → t ≤ d.price)

omit [DecidableEq I] in
theorem Surcharge.cost (h : Surcharge t l) : (depthKey l:ℚ) * t ≤ price l := by
  induction l with
  | nil => simp [depthKey]
  | cons d l ih =>
    have hd := h d (by simp)
    have hc := ih (fun e he => h _ (List.mem_cons_of_mem _ he))
    rw [price_cons,depthKey]
    by_cases hh : d.keys.Nonempty
    · rw [ite_eq_left hh,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (hd.2 hh) hc
    · rw [ite_eq_right hh,Nat.zero_add]; exact hc.trans (le_add_of_nonneg_left hd.1)

omit [DecidableEq I] in
theorem Window.spread (h : Window m l) (hp : Surcharge t l)
    (ht : 0 ≤ t) (hs : 2*b ≤ (m:ℚ)*t) : Spaced b l := by
  intro P d M e R he hne
  have h1 : (m:ℚ) ≤ depthKey M := by exact_mod_cast h P d M e R he hne
  subst l
  have hm : Surcharge t M := by
    intro f hf
    exact hp f (by simp [hf])
  have h2 := (mul_le_mul_of_nonneg_right h1 ht).trans hm.cost
  rw [price_cons]
  linarith only [hs,h2,(hp d (by simp)).1,(hp e (by simp)).1]

theorem window_delivery (ht : Tape g a H L u h b x y l) (h1 : Window m l)
    (hp : Surcharge t l) (hb : 0 ≤ b) (hh : 0 ≤ h) (hprev : h ≤ 2*b)
    (htax : 0 ≤ t) (hsize : 2*b ≤ (m:ℚ)*t) (hc : price l ≤ c) (hs : allKeys l ⊆ S) :
    Deliver g a H u (L ∪ S) x y c (4*b) := by
  obtain ⟨T,hT,v,hv,n,hq⟩ := clean hb hh ht (h1.spread hp htax hsize)
  intro P hx
  obtain ⟨Q,hq',he⟩ := hq.account hb hprev P hx
  exact ⟨Q,hq'.allow (union_subset_union (Subset.refl _) (hT.trans hs)),
    he.trans (add_le_add (hv.trans hc) le_rfl)⟩

omit [DecidableEq I] in
theorem Window.unique (h : l.Pairwise fun a b => Disjoint a.keys b.keys) (m : ℕ) :
    Window m l := by
  intro P d M e R he hn
  subst l
  have h1 := (List.pairwise_append.mp h).2.1
  exact False.elim (hn ((List.pairwise_cons.mp h1).1 e (by simp)))

end
end R67.Parcel
