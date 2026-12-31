import RP.SF167.TimeVisible
import RP.SF167.DeskMemory

namespace Tempo
open Finset QCode R67
section
variable {α : Type}
def best (c : α → ℚ) (a b : α) := if c a<c b then a else b

theorem cheapest (l : List α) (c : α → ℚ) (x : α) :
    l.reverse.foldr (best c) x = ForestDP.argmin c l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,ih,ForestDP.argmin]
    rfl

theorem best_found (l : List α) (c : α → ℚ) (x : α) :
    l.foldr (best c) x = x ∨ l.foldr (best c) x ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons a t ih =>
    rw [List.foldr_cons,best]
    split
    · exact .inr List.mem_cons_self
    exact ih.imp_right (List.mem_cons_of_mem _)

theorem minimum_set (S : Finset ℚ) (h : S.Nonempty) :
    (firstMin id S.serial).getD 0=S.min' h := by
  rcases firstMin_spec id S.serial with he|⟨a,he,ha,hf⟩
  · exact (h.ne_empty (serial_eq_nil.mp he.2)).elim
  rw [he]
  exact le_antisymm (le_min' S h a (fun _ he => hf _ (mem_serial.mpr he)))
    (min'_le S a (mem_serial.mp ha))
end

instance codeBool : QCode Bool where
  word b := [if b then 1 else 0]
  sep := by
    intro x y h
    cases x <;> cases y <;> simp_all

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)} {u : ∀ i,A i}
    {f : ∀ i,A i → ℚ}

theorem Ready.cheapest (hl : Ready m x l) (hf : CanCall m x f) (hu : Ready m x u) :
    Ready m x (fun i => ForestDP.argmin (f i) (l i) (u i)) := by
  have ht : Tame m x u (fun i => (l i).reverse) (fun i => best (f i)) := by
    apply Tame.within (hu.space.add hl.reverse.space)
    intro i t he
    rcases best_found t (f i) (u i) with h|h
    · rw [h];exact Nat.le_add_right ..
    exact (room.member m (he.subset h)).trans (Nat.le_add_left ..)
  exact (hl.reverse.induct hu ht (fun r a b ha hb _ =>
    ((hf r a ha).ratLt (hf r b hb)).ite ha hb)).change fun _ => Tempo.cheapest ..

theorem Ready.minimum {S : I → Finset ℚ} (h : Ready m x S) (he : ∀ i,(S i).Nonempty) :
    Ready m x (fun i => (S i).min' (he i)) :=
  ((h.serial.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption
    (Ready.fixed _ _ 0)).change fun i => minimum_set _ (he i)

theorem Ready.head {l : ∀ i,List (A i)} (hl : Ready m x l) (hne : ∀ i,l i≠[]) :
    Ready m x (fun i => (l i).head (hne i)) :=
  hl.headOpt.unwrap fun _ => List.head?_eq_some_head _

theorem Ready.flag {b : I → Bool} (hb : Ready m x b) :
    Judge m x (fun i => b i=true) := hb.eq (Ready.fixed ..)

theorem Judge.bit {p : I → Prop} [DecidablePred p] (hp : Judge m x p) :
    Ready m x (fun i => decide (p i)) :=
  (hp.ite (Ready.fixed _ _ true) (Ready.fixed _ _ false)).change
    fun i => by by_cases h : p i <;> simp [h]

theorem Ready.filterBool (hl : Ready m x l) (p : ∀ i,A i → Bool)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ l (j i)) → Judge m y (fun i => p (j i) (a i)=true)) :
    Ready m x (fun i => (l i).filter (p i)) :=
  (hl.filter (fun i a => p i a=true) body).change fun _ => by simp
end Tempo
