import Word3.LinkScope

/-! Compile a fixed list of local plans to consecutive scratch outputs.
Each plan runs with the preceding values live below its first register. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Ram
open scoped Classical

variable {X Y : Type} {C : Context X} {E : Context Y} {x : X} {y : Y}
  {D : Device} {f : X → ℤ} {v : X → ℕ} {π : Y → X}
  {r b c z : ℕ} {m n : Store} {body : Code}

def Writes (x : X) (m : Store) : ℕ → List (X → ℤ) → Prop
  | _, [] => True
  | a, f::fs => m a=f x ∧ Writes x m (a+1) fs

def runBatch (C : Context X) (fs : List (X → ℤ)) (a : ℕ) (body : Code) (b : ℕ) :=
  ∀ z ≥ b, ∀ x D m, Enough C z x D → C.ready x D m → Ram.Fits D.limit m →
    Achieves D body m (fee (C.n x) z) fun n =>
      Writes x n a fs ∧ Keep m n a (C.fence x)

theorem compile_many {fs : List (X → ℤ)} (a : ℕ) (low : C.first ≤ a)
    (h : ∀ f ∈ fs, Fast C f) :
    ∃ body b, runBatch C fs a body b := by
  induction fs generalizing a with
  | nil =>
    refine ⟨.skip,0,?_⟩
    intro z _ x D m _ _ _
    exact (Achieves.skip ⟨trivial,Keep.refl _ _ _⟩).le
      (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt (bits_two _)))
  | cons f fs ih =>
    obtain ⟨p⟩ := (h _ List.mem_cons_self).program a low
    obtain ⟨q,b,hb⟩ := ih (a+1) (by omega) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨.seq p.code q,p.finish+p.word+p.clock+b+3,?_⟩
    intro z hz x D m ok live fit
    have init := ok.init live fit (by omega : p.finish ≤ z) (by omega : p.word ≤ z)
    obtain ⟨n,t,r,c,k,v⟩ := p.run init
    obtain ⟨u,t',r',c',w',k'⟩ := hb b le_rfl x D n (ok.into (by omega))
      (init.after r k low le_rfl).data (r.safe fit)
    have h0 : t+t'+1 ≤ fee (C.n x) z := by
      have c₁ := plus_bound (bits_two _) c c'
      have c₂ := plus_bound (bits_two _) c₁ (fixed (bits_two (C.n x)) 1)
      exact c₂.trans (fee_mono _ (by omega))
    exact ⟨_,_,r.seq r',h0,⟨(k' _ (.inl (by omega))).trans v,w'⟩,
      (k.expand le_rfl init.room).trans (k'.expand (by omega) le_rfl)⟩

theorem four_values {g u v : X → ℤ} (low : C.first ≤ 40)
    (h : Fast C f) (k : Fast C g) (i : Fast C u) (j : Fast C v) :
    ∃ body b, ∀ z ≥ b, ∀ x D m, Enough C z x D → C.ready x D m → Ram.Fits D.limit m →
      Achieves D body m (fee (C.n x) z) fun n =>
        n 40=f x ∧ n 41=g x ∧ n 42=u x ∧ n 43=v x ∧ Saves (C.fence x) 40 m n := by
  obtain ⟨body,b,hb⟩ := compile_many (fs:=[f,g,u,v]) 40 low (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> assumption)
  refine ⟨body,b,?_⟩
  intro z hz x D m e live fit
  refine (hb z hz x D m e live fit).imp fun n hn => ?_
  have he := hn.1
  simp only [Writes] at he
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,⟨fun _ _ h _ => hn.2 _ (.inl h),
    fun _ h => hn.2 _ (.inr h)⟩⟩

end Word3.Probe.Link
