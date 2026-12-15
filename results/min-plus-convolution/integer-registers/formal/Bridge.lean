import Signed

/-!
The merge loop receives the anchor array and the recount array computed
by the last two stages. It needs a single scan for the winning block and
a single scan to add its fellow winners' multiplicities.
-/
namespace MinPlus.Signed

def localX (A B : List Int) (b g i : Nat) := X A B (g*b+i)
def localY (A B : List Int) (b k g i : Nat) := Y A B (b*b) (k+b*b-(g*b+i))

def combine (A B : List Int) (b k : Nat) (p : Nat → Nat) (n : Nat → Int) : Out :=
  let v := fun g => score A B (b*b) k (g*b+p g)
  let w := Diag.winner b v
  let s := v w
  decode A B k (w*b+p w) s (Diag.gather b v n s)

variable {A B : List Int} {b k : Nat} {p : Nat → Nat} {n : Nat → Int}

theorem gather_congr (b : Nat) (v : Nat → Nat) (n₁ n₂ : Nat → Int)
    (s : Nat) (hn : ∀ g, g < b → n₁ g = n₂ g) :
    Diag.gather b v n₁ s = Diag.gather b v n₂ s := by
  rw [Diag.gather_eq, Diag.gather_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  rw [hn g (List.mem_range.mp hg)]

theorem combine_ok (hb : 0 < b) (hN : A.length+B.length ≤ b*b) (hk : k < slots A B)
    (hp : ∀ g, g < b → Diag.Best (localX A B b g) (localY A B b k g) b 0 (p g))
    (hn : ∀ g, g < b → n g = Diag.recount (localX A B b g) (localY A B b k g) b (p g)) :
    Spec A B k (combine A B b k p n) := by
  let F := fun g i => score A B (b*b) k (g*b+i)
  let v := fun g => F g (p g)
  let w := Diag.winner b v
  let a := w*b + p w
  have h : ∀ g, g < b → p g < b ∧ ∀ i, i < b → F g i ≤ F g (p g) := by
    intro g hg
    refine ⟨(hp g hg).1, fun i hi => ?_⟩
    have hu := (hp g hg).2 i hi
    rw [Diag.score_zero, Diag.score_zero] at hu
    exact hu
  have he : ∀ i, F (i/b) (i%b) = score A B (b*b) k i := by
    intro i
    unfold F
    rw [Nat.div_add_mod' i b]
  have ha := Diag.flat_best F p hb h
  change a < b*b ∧ F (a/b) (a%b) = v w ∧
      ∀ j, j < b*b → F (j/b) (j%b) ≤ v w at ha
  simp only [he] at ha
  have nc : ∀ g, g < b → n g = Diag.blockCount b F p g := by
    intro g hg
    rw [hn g hg, Diag.recount_eq]
    rfl
  have ht := Diag.tally_flat F p hb h
  change Diag.gather b v (Diag.blockCount b F p) (v w) =
      ((List.range (b*b)).map fun j => if F (j/b) (j%b) = v w then (1:Int) else 0).sum at ht
  rw [← gather_congr b v n (Diag.blockCount b F p) (v w) nc] at ht
  simp only [he] at ht
  have hm : ∀ j, j < b*b → score A B (b*b) k j ≤ score A B (b*b) k a := by
    rw [ha.2.1]
    exact ha.2.2
  have hcounts : Diag.gather b v n (v w) = ((List.range (b*b)).map fun j =>
      if score A B (b*b) k j = score A B (b*b) k a then (1:Int) else 0).sum := by
    rw [ha.2.1]
    exact ht
  exact decode_ok hN hk ha.1 hm hcounts

def outputs (A B : List Int) (b : Nat) (P : Nat → Nat → Nat) (C : Nat → Nat → Int) :=
  (List.range (slots A B)).map (fun k => combine A B b k (P k) (C k))

theorem outputs_ok {P : Nat → Nat → Nat} {C : Nat → Nat → Int}
    (hb : 0 < b) (hN : A.length+B.length ≤ b*b)
    (hp : ∀ k, k < slots A B → ∀ g, g < b →
      Diag.Best (localX A B b g) (localY A B b k g) b 0 (P k g))
    (hn : ∀ k, k < slots A B → ∀ g, g < b →
      C k g = Diag.recount (localX A B b g) (localY A B b k g) b (P k g)) :
    Solved A B (outputs A B b P C) := by
  unfold Solved outputs
  refine ⟨by simp, fun k hk => ?_⟩
  have hk' : k < slots A B := by simpa only [List.length_map, List.length_range] using hk
  rw [List.getElem_map, List.getElem_range]
  exact combine_ok hb hN hk' (hp k hk') (hn k hk')

end MinPlus.Signed
