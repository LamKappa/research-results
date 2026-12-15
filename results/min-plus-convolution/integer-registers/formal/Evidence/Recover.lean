import Evidence.Orthogonal

namespace Evidence.Band
open RealT4 RealT4.AP
variable {p s u D : ℕ} [Fact p.Prime] {g : ZMod p} {M : Matrix}
  {X : List Left} {Y : List Right} {Q : List Ask}

theorem recover (G : Group u s D X Y Q)
    (h : Reduced g s M) (hg : IsPrimitiveRoot g s) (hs : s=p-1)
    {t : Query} (ht : t ∈ jobs D Q) :
    weigh (2*s*D) (point g D (route u s D Q t.1) (slotOf D t))
        (digit s D (route u s D Q) M X Y (jobs D Q)) =
      (rawAnswer X Y (bare t) 0 : ZMod p) := by
  let r := route u s D Q
  have ha := (active G ht).2.2
  rw [moment _ _ _ _ _ (fun z hz => (active G hz).2.1)]
  unfold rawAnswer answer
  rw [totalCast]
  apply total_congr; intro x hx
  rw [totalCast]
  apply total_congr; intro y hy
  have hxr := same G ht (G.ok.xf x hx).1
  have hb : x.2.2.1=0 := by have := (G.ok.xf x hx).2.2.1; omega
  rw [total_unique (uniqueJobs D Q) ht]
  · by_cases he : edge s r x y t = true
    · rw [ite_eq_left he, pairEval h hg hs (of_decide_eq_true he).1 ha ha (active G ht).2.1]
      obtain ⟨_,hyx,hyt⟩ := of_decide_eq_true he
      simp [r,hxr,bare,wt,hyx,hyt,hb,G.left x hx,G.right y hy]
    · rw [ite_eq_right he]
      have he' : ¬(x.1=t.1 ∧ x.2.1=y.1 ∧ y.2.1=t.2.1) := by
        rintro ⟨e,e₁,e₂⟩
        apply he
        exact decide_eq_true ⟨by unfold r; rw [e]; exact ha,e₁,e₂⟩
      simp only [bare,hb,and_true,wt]
      by_cases eq : x.1=t.1
      · have hn : ¬(x.2.1=y.1 ∧ y.2.1=t.2.1) := fun a => he' ⟨eq,a⟩
        simp [eq,hn]
      · simp [eq]
  · intro z hz hne
    split
    next he =>
      have hz' := active G hz
      rw [pairEval h hg hs (of_decide_eq_true he).1 hz'.2.2 ha hz'.2.1]
      exact ite_eq_right fun hh =>
        hne (uniq hz ht ((same G ht (G.ok.tag_ok (List.mem_filter.mp hz).1).1).mp hh.2.1) hh.2.2)
    · rfl

/-- Folding is two direct reads per output. The padded expansion has
exactly two cycles, the last coefficient in the second cycle is zero. -/
def pairDigit (p s D : ℕ) (c : ℕ → ℤ) (v a : ℕ) :=
  (c (a*D+v) : ZMod p) + (c ((s+a)*D+v) : ZMod p)

theorem along {R : Type} [CommRing R] (s D : ℕ) (w : ℕ → R) (v : ℕ)
    (hv : v < D) (c : ℕ → ℤ) :
    weigh (s*D) (fun e => if e%D=v then w (e/D) else 0) c =
      ∑ a ∈ Finset.range s, w a * (c (a*D+v) : R) := by
  induction s with
  | zero => simp [weigh]
  | succ s ih =>
    unfold weigh at *
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_range.mpr hv)]
    · dsimp only
      rw [Nat.mul_comm s D,Nat.mul_add_mod,Nat.mod_eq_of_lt hv,ite_eq_left rfl,
        Nat.mul_add_div (show 0<D by omega),Nat.div_eq_of_lt hv,Nat.add_zero]
    · intro j hj hjv
      have hx := Finset.mem_range.mp hj
      dsimp only
      rw [Nat.mul_comm s D,Nat.mul_add_mod,Nat.mod_eq_of_lt hx,ite_eq_right hjv,zero_mul]

theorem fold_eq (hg : IsPrimitiveRoot g s) (c : ℕ → ℤ) (t v : ℕ) (hv : v < D) :
    weigh (2*s*D) (point g D t v) c =
    ∑ a ∈ Finset.range s, g^(t*a)*pairDigit p s D c v a := by
  rw [show point g D t v = fun e => if e%D=v then g^(t*(e/D)) else 0 from rfl,
      along (2*s) D (fun a => g^(t*a)) v hv, two_mul, Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [Nat.mul_add t, Nat.mul_comm t s,pow_add,pow_mul g s t,hg.pow_eq_one,one_pow,one_mul,
    pairDigit,mul_add]

end Evidence.Band
