import RealT4.Iter

namespace RealT4.Machine

variable {X Y A : Type} [Fmt X] [Fmt Y] [Fmt A] {M : ℕ} {p : Code (X × A × Y) Y}

theorem reverse_extend (x : X) (l : List A) (f : List A → Y) (cost : ℕ)
    (step : ∀ a as', (a::as').Sublist l →
      Runs M p (x,a,f as') (f (a::as')) cost)
    (tail : List A) (u : Y) (b : ℕ)
    (ht : Runs M (.scan p) (x,tail,f l) u b) :
    Runs M (.scan p) (x,l.reverse++tail,f []) u (l.length*(cost+5)+b) := by
  induction l generalizing tail b with
  | nil => simpa
  | cons a l ih =>
    have h := ih (fun a' q hsub => step a' q (hsub.cons _))
      (a::tail) (cost+b+5) (.scanCons (step a l (.refl _)) ht le_rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact h.relax (by rw [List.length_cons,Nat.succ_mul]; omega)

/-- A right fold uses a reversed list and a forward scan, including its last empty test. -/
def foldrP (p : Code (X × A × Y) Y) : Code (X × List A × Y) Y :=
  .seq (.bind (.seq (.gate (.fst R)) revP)
    (.gate (.pair (.fst L) (.pair R (.snd (.snd L)))))) (.scan p)

theorem foldr_scan (x : X) (l : List A) (f : List A → Y) (cost : ℕ)
    (step : ∀ a as', (a::as').Sublist l →
      Runs M p (x,a,f as') (f (a::as')) cost) :
    Runs M (.scan p) (x,l.reverse,f []) (f l) (1+l.length*(cost+6)) := by
  have h := reverse_extend x l f cost step [] (f l) 1 (.scanNil le_rfl)
  rw [List.append_nil] at h
  exact h.relax (by nlinarith)

theorem foldr_runs (x : X) (l : List A) (f : List A → Y) (cost : ℕ)
    (step : ∀ a as', (a::as').Sublist l →
      Runs M p (x,a,f as') (f (a::as')) cost) :
    Runs M (foldrP p) (x,l,f []) (f l) (32+l.length*(cost+18)) := by
  have hs := foldr_scan x l f cost step
  apply Runs.seq (y:=(x,l.reverse,f [])) (a:=30+l.length*12) (b:=1+l.length*(cost+6))
  · apply Runs.bind (y:=l.reverse) (a:=15+l.length*12) (b:=13)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 4))
        (rev_runs l) (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact hs
  · nlinarith

/-- Input size is computed, rather than obtained from a proof witness. -/
def lengthP : Code (List A) ℕ :=
  .seq (.gate (.pair (.lit 0) (.pair .arg (.lit 0))))
    (.scan (.gate (.nat .add (.snd R) (.lit 1))))

theorem length_runs (xs : List A) (hx : xs.length ≤ M) :
    Runs M lengthP xs xs.length (8+xs.length*10) := by
  have scan : ∀ (l : List A) (j : ℕ), j+l.length ≤ M →
      Runs M (.scan (.gate (.nat .add (.snd R) (.lit 1)))) (0,l,j) (j+l.length)
        (1+l.length*10) := by
    intro l
    induction l with
    | nil => intro j _; exact .scanNil (by simp)
    | cons a l ih =>
      intro j h
      rw [List.length_cons] at h
      rw [List.length_cons,show j+(l.length+1) = (j+1)+l.length by omega]
      refine .scanCons (z:=j+1) (b:=5) ?_ (ih _ (by omega)) ?_
      · refine .gate rfl ?_ (by simp [Gate.size])
        simp only [Gate.safe, Gate.val, Arith.act,true_and]
        exact ⟨by omega,show j+1 ≤ M by omega⟩
      · rw [Nat.succ_mul]; omega
  have h := scan xs 0 (by simpa)
  rw [zero_add] at h
  exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 6)) h (by omega)

end RealT4.Machine
