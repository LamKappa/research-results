import EF.Structural
import Mathlib.Data.Finset.Max

noncomputable section
namespace OBP.EF

def Possible (f : Choice) : Prop := ∀ (x : Item) (l : List Bin), ∃ r, Takes f x l r

def eval (f : Choice) (hf : Possible f) : List Item → List Bin
  | [] => []
  | x :: xs => Classical.choose (hf x (eval f hf xs))

theorem eval_step {f : Choice} (hf : Possible f) (x : Item) (xs : List Item) :
    Takes f x (eval f hf xs) (eval f hf (x :: xs)) := by
  rw [eval]; exact Classical.choose_spec (hf x (eval f hf xs))

def make (f : Choice) (hf : Possible f) : Online where
  run := eval f hf
  nil := rfl
  step x xs _ := by
    have s := eval_step hf x xs
    generalize eval f hf xs = b at s ⊢
    generalize eval f hf (x::xs) = c at s ⊢
    cases s with
    | fresh => exact .fresh _
    | reuse p b q hc _ => exact .reuse p b q hc

theorem obeys_make {f : Choice} (hf : Possible f) : Obeys (make f hf) f :=
  fun x xs _ => eval_step hf x xs

theorem Small.mono {b : Bin} {u v : ℝ} (h : Small u b) (le : u ≤ v) : Small v b := by
  obtain ⟨x,hx,hs⟩ := h
  exact ⟨x,hx,hs.trans le⟩

theorem ff_micro (θ : ℝ) : Obeys firstFit (Micro θ) := by
  intro x xs hv
  have h := firstFit_isFF x xs hv
  generalize firstFit.run xs = l at h ⊢
  generalize firstFit.run (x :: xs) = r at h ⊢
  cases h with
  | fresh _ hn => exact .fresh _ hn
  | reuse p b q hc he => exact .reuse p b q hc (fun _ => he)

def Hybrid (θ : ℝ) : Choice := fun x p b q =>
  Micro θ x p b q ∧ (θ < x.s → ∀ c ∈ p, ¬Can c x)

theorem newest (x : Item) (l : List Bin) (h : ∃ b ∈ l, Can b x) :
    ∃ p b q, l = p ++ b :: q ∧ Can b x ∧ ∀ c ∈ p, ¬Can c x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : Can a x
    · exact ⟨[],a,l,rfl,ha,by simp⟩
    obtain ⟨b,hb,hc⟩ := h
    rcases List.mem_cons.mp hb with rfl|hb
    · contradiction
    obtain ⟨p,b,q,rfl,ht,hn⟩ := ih ⟨b,hb,hc⟩
    exact ⟨a::p,b,q,rfl,ht,List.forall_mem_cons.mpr ⟨ha,hn⟩⟩

theorem hybrid_possible (θ : ℝ) : Possible (Hybrid θ) := by
  intro x l
  by_cases h : ∃ b ∈ l, Can b x
  · rcases le_or_gt x.s θ with hs|hs
    · obtain ⟨p,b,q,rfl,hc,hn⟩ := FF.oldest x l h
      exact ⟨_,.reuse p b q hc ⟨fun _ => hn,fun h => (hs.not_gt h).elim⟩⟩
    obtain ⟨p,b,q,rfl,hc,hn⟩ := newest x l h
    exact ⟨_,.reuse p b q hc ⟨fun h => (hs.not_ge h).elim,fun _ => hn⟩⟩
  exact ⟨_,.fresh l (fun b hb hc => h ⟨b,hb,hc⟩)⟩

theorem hybrid_micro {A : Online} {θ : ℝ} (h : Obeys A (Hybrid θ)) :
    Obeys A (Micro θ) := by
  intro x xs hv
  have s := h x xs hv
  generalize A.run xs = b at s ⊢
  generalize A.run (x::xs) = c at s ⊢
  cases s with
  | fresh _ hn => exact .fresh _ hn
  | reuse p b q hc he => exact .reuse p b q hc he.1

end OBP.EF
