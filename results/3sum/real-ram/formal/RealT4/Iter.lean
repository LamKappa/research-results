import RealT4.MemoryMachine

namespace RealT4.Machine

variable {X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z] {M N : ℕ}

theorem Gate.mono (hm : M ≤ N) {g : Gate X Y} {x : X} (h : g.safe M x) : g.safe N x := by
  induction g <;> simp only [Gate.safe] at h ⊢
  all_goals first | apply hm.trans' h | tauto | grind

theorem Runs.relax {p : Code X Y} {x y t u}
    (h : Runs M p x y t) (ht : t ≤ u) : Runs M p x y u := by
  cases h with
  | gate he hs ha => exact .gate he hs (ha.trans ht)
  | bind hp hq ha => exact .bind hp hq (ha.trans ht)
  | seq hp hq ha => exact .seq hp hq (ha.trans ht)
  | branch hs hp ha => exact .branch hs hp (ha.trans ht)
  | scanNil ha => exact .scanNil (ha.trans ht)
  | scanCons hp hq ha => exact .scanCons hp hq (ha.trans ht)
  | loop v b he hk hv hn hs hb ha => exact .loop v b he hk hv hn hs hb (ha.trans ht)

theorem Runs.widen {p : Code X Y} {x y t}
    (h : Runs M p x y t) (hm : M ≤ N) : Runs N p x y t := by
  induction h with
  | gate hv hs ht => exact .gate hv (Gate.mono hm hs) ht
  | bind _ _ ht hp hq => exact .bind hp hq ht
  | seq _ _ ht hp hq => exact .seq hp hq ht
  | branch hs _ ht hp => exact .branch (Gate.mono hm hs) hp ht
  | scanNil ht => exact .scanNil ht
  | scanCons _ _ ht hp hq => exact .scanCons hp hq ht
  | loop v b he hk hv hn hs _ ht hb =>
    exact .loop v b he (hk.trans hm) hv (Gate.mono hm hn) (Gate.mono hm hs) hb ht

def revP : Code (List X) (List X) :=
  .seq (.gate (.pair (.lit 0) (.pair .arg .nil)))
    (.scan (.gate (.cons (.fst R) (.snd R))))

theorem rev_scan (xs acc : List X) :
    Runs M (.scan (.gate (.cons (.fst R) (.snd R)))) (0,xs,acc)
      (xs.reverse++acc) (1+xs.length*12) := by
  induction xs generalizing acc with
  | nil => exact .scanNil (by simp)
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .scanCons (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 7))
      (ih (x::acc)) (by rw [List.length_cons, Nat.succ_mul]; omega)

theorem rev_runs (xs : List X) : Runs M revP xs xs.reverse (8+xs.length*12) := by
  have h := rev_scan (M:=M) xs []
  rw [List.append_nil] at h
  exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 6)) h (by omega)

/-- Map a program over a list in its original order. cons and the final reverse
are both charged. -/
def mapStep (p : Code (Z × X) Y) : Code (Z × X × List Y) (List Y) :=
  .bind (.seq (.gate (.pair L (.fst R))) p) (.gate (.cons R (.snd (.snd L))))

def mapP (p : Code (Z × X) Y) : Code (Z × List X) (List Y) :=
  .seq (.seq (.gate (.pair L (.pair R .nil))) (.scan (mapStep p))) revP

theorem map_scan {p : Code (Z × X) Y} {z : Z} {f : X → Y} {b : ℕ}
    (xs : List X) (acc : List Y) (hr : ∀ x ∈ xs, Runs M p (z,x) (f x) b) :
    Runs M (.scan (mapStep p)) (z,xs,acc) ((xs.map f).reverse++acc)
      (1+xs.length*(b+20)) := by
  induction xs generalizing acc with
  | nil => exact .scanNil (by simp)
  | cons x xs ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply Runs.scanCons (z:=f x::acc) (b:=b+15) (c:=1+xs.length*(b+20))
    · apply Runs.bind (y:=f x) (a:=7+b) (b:=7)
      · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 6))
          (hr x (by simp)) (by omega)
      · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
      · omega
    · exact ih _ (fun y hy => hr y (by simp [hy]))
    · rw [List.length_cons, Nat.succ_mul]; omega

theorem map_runs {p : Code (Z × X) Y} {z : Z} {f : X → Y} {b : ℕ}
    (xs : List X) (hr : ∀ x ∈ xs, Runs M p (z,x) (f x) b) :
    Runs M (mapP p) (z,xs) (xs.map f) (20+xs.length*(b+32)) := by
  have h := map_scan (f:=f) xs [] hr
  rw [List.append_nil] at h
  have h₁ := Runs.seq (p:=.gate (.pair L (.pair R .nil)))
    (x:=(z,xs)) (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 7)) h le_rfl
  have h₂ := Runs.seq h₁ (rev_runs _) le_rfl
  rw [List.reverse_reverse, List.length_reverse, List.length_map] at h₂
  exact h₂.relax (by nlinarith)

end RealT4.Machine
