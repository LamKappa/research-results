import RealT4.Lots

namespace RealT4.Search

/-- Signed-prefix searches also work. Only the two bracket values are needed. -/
def probe (n : ℕ) (s : Cut) := Nat.min (middle s+1) n
def sampled (n : ℕ) (f : ℕ → Bool) (j : ℕ) := f (Nat.min (j+1) n)
def step (n : ℕ) (f : ℕ → Bool) (s : Cut) := Search.change s (f (probe n s))
def seek (h n : ℕ) (f : ℕ → Bool) := (trace n (sampled n f) h).1

theorem transition {n h : ℕ} (f : ℕ → Bool) (hn : n < 2^h)
    (h₀ : f 0=true) (h₁ : f n=false) :
    let j := seek h n f
    j < n ∧ f j=true ∧ f (j+1)=false := by
  let t := sampled n f
  let x j := trace n t j
  have inv : ∀ j, (x j).2 < n ∧ f (x j).1=true ∧ f ((x j).2+1)=false ∨
      (x j).2=n ∧ f (x j).1=true ∧ f n=false := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨rfl,h₀,h₁⟩
    | succ j ih =>
      have he : x (j+1) = step n f (x j) := rfl
      rw [he]
      unfold step change
      by_cases hs : (x j).1 < (x j).2
      · rw [ite_eq_left hs]
        have ha : (x j).2 ≤ n := (safe n t j).2
        have hb : middle (x j) < (x j).2 := by unfold middle;omega
        rw [show probe n (x j)=middle (x j)+1 from Nat.min_eq_left (hb.trans_le ha)]
        split <;> rename_i hk
        · rcases ih with ⟨a,_,b⟩|⟨a,_,b⟩
          · exact Or.inl ⟨a,hk,b⟩
          · exact Or.inr ⟨a,hk,b⟩
        · exact Or.inl ⟨hb.trans_le ha,ih.elim (fun h => h.2.1) (fun h => h.2.1),
              Bool.eq_false_iff.mpr hk⟩
      · simpa [hs]
  have hclosed : (x h).1=(x h).2 := closed hn t
  change (x h).1 < n ∧ f (x h).1=true ∧ f ((x h).1+1)=false
  rcases inv h with ⟨a,b,c⟩|⟨a,b,_⟩
  · exact ⟨hclosed.trans_lt a,b,by rw [hclosed];exact c⟩
  · rw [hclosed,a,h₁] at b
    contradiction

end RealT4.Search

noncomputable section
namespace RealT4.Circuit
open RealT4.Search RealT4.Machine

variable {I J X A Y : Type} [Fmt X] [Fmt A] [Fmt Y]
  {C : Context I X} {n : I → ℕ} {l : I → List A}

/-- A numerical bracket, computed locally, with explicit logarithmic depth. -/
structure Extent (C : Context I X) (n : I → ℕ) where
  count : Eval C.unit n
  width : Width C
  lt : ∀ i, n i < 2^width.n i

def sizing (n : I → ℕ) (en : Eval C.unit n) : Extent C n where
  count := en
  width := Width.publicSize C en.bounded.k
  lt i := ((en.bounded.le i).trans (words_mono _ (Nat.le_add_right _ 2))).trans_lt
    (addr_spec _ _).full

def Extent.pull (s : Extent C n) (D : Context J Y) (r : J → I)
    (he : ∀ j, D.level j = C.level (r j)) (env : Eval D.unit (fun j => C.data (r j))) :
    Extent D (fun j => n (r j)) :=
  ⟨Eval.unitUse (C:=C) s.count D.unit r he env,s.width.per D r he env,fun _ => s.lt _⟩

/-- Uniform whole-batch method for a Boolean prefix test. -/
structure BatchTest (C : Context I X) (n : I → ℕ) (A : Type) [Fmt A]
    (ok : I → A → Prop) (test : I → A → ℕ → Bool) where
  apply : ∀ {J Y : Type} [Fmt Y] (D : Context J Y) (r : J → I)
    (_he : ∀ j, D.level j=C.level (r j)) (_hv : ∀ j, D.vol j=C.vol (r j))
    (_env : Eval D.unit (fun j => C.data (r j))) {xs : J → List (A × ℕ)}
    (_qs : Batch D xs)
    (_good : ∀ j, ∀ t ∈ xs j, ok (r j) t.1 ∧ t.2 ≤ n (r j)),
    Batch D (fun j => (xs j).map (fun t => test (r j) t.1 t.2))

variable {ok : I → A → Prop} {test : I → A → ℕ → Bool}

def searchState (n : I → ℕ) (l : I → List A) (test : I → A → ℕ → Bool) (i : I) (j : ℕ) :=
  (l i).map (fun a => (a,trace (n i) (sampled (n i) (test i a)) j))

def stateBound (s : Extent C n) (lq : Batch C l) (test : I → A → ℕ → Bool) :
    StateOK C s.width.n (searchState n l test) where
  k := C.w+1+lq.eval.k+s.count.bounded.k
  safe := by
    intro i j _
    apply (ok_list _).mpr
    intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have ho := (ok_list _).mp (lq.eval.safe i) a ha
    have hp := safe (n i) (sampled (n i) (test i a)) j
    have hs : n i ≤ words (C.level i) (C.w+1+lq.eval.k+s.count.bounded.k) :=
      (s.count.bounded.le i).trans (words_mono (C.level i) (Nat.le_add_left _ _))
    exact ⟨input_mono ho (words_mono _ (Nat.le_add_right _ _)),hp.1.trans (hp.2.trans hs),
      hp.2.trans hs⟩

end RealT4.Circuit
