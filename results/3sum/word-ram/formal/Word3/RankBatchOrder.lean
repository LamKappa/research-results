import Word3.RankTypeBuild

/-! Recycle the one-slot coordinate decoder. Only strict monotonicity
matters here. The row pass rereads its own digits from the ordinal. -/

namespace Word3.Rank.Deploy.TypeRead
open Word3.Ram BinData
variable {d k s w t f u : ℕ} {m : Store}

def ordered : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (pop 0) (ordered k)

theorem ordered_run (I : Store) (r : ℕ) (hs : s ≤ w) (hk : 60 < s) (hd : 0 < d)
    (ht : t ≤ w) (hf : f ≤ 1) (m45 : m 45 = d) (m54 : m 54 = t)
    (m55 : m 55 = f) (m56 : m 56 = u) :
    ∃ out, Run I r s w (ordered k) m out (k*85+1) ∧
      (out 55 ≠ 0 ↔ f ≠ 0 ∧ Ordered (digits hd k t) u) ∧
      ∀ i, i < 54 ∨ 60 < i → out i = m i := by
  induction k generalizing t u f m with
  | zero =>
    refine ⟨m,.skip,?_,fun _ _ => rfl⟩
    have ho : Ordered (digits hd 0 t) u := ⟨fun {i} => i.elim0,fun i => i.elim0⟩
    simp [m55,ho]
  | succ k ih =>
    obtain ⟨v,rr,h54,h55,h56,_,hkeep⟩ :=
      pop_run (k := 0) I r hs hk hd ht hf m45 m54 m55 m56
    have hflag : stepFlag f (t%d) u ≤ 1 := by unfold stepFlag;split <;> simp [hf]
    obtain ⟨out,run,pass,keep⟩ := ih ((Nat.div_le_self _ _).trans ht)
      hflag ((hkeep _ (Or.inl (by decide))).trans m45) h54 h55 h56
    rw [show k.succ*85+1 = 84+(k*85+1)+1 by omega]
    refine ⟨_,.seq rr run,?_,fun i hi => (keep _ hi).trans (hkeep _ hi)⟩
    rw [pass,ordered_digits,stepFlag]
    split <;> rename_i he <;> simp [he]

end Word3.Rank.Deploy.TypeRead

namespace Word3.Rank.Deploy.Job
open Word3.Ram TypeRead BinData
variable {p k i s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store}

def checkOrder (k : ℕ) : Code :=
  .seq (block [.copy 54 (header k+38),.const 55 1,.copy 56 45]) (ordered (k+k))

theorem checkOrder_run (I : Store) (r : ℕ) (cap : J.Capacity s w K reserve)
    (hi : i < J.coordinates) (dim : m 45 = J.dim) (idx : m (header k+38) = i) :
    ∃ out, Run I r s w (checkOrder k) m out ((k+k)*85+54) ∧
      (out 55 ≠ 0 ↔ ∃ z, asFrame (BinData.digits cap.reg.dim (k+k) i) = some z) ∧
      J.stored m out := by
  have ord := cap.reg.order
  have hh := J.span_eq
  have hn := cap.steps
  have hd := cap.digit_limit
  have : J.dim = J.d+1 := rfl
  let ins : List Instr := [.copy 54 (header k+38),.const 55 1,.copy 56 45]
  let vs : List ℤ := [i,1,J.dim]
  have ok : Ready I r s w m ins vs := by
    simp [Ready,ins,vs,Instr.value,Instr.access,Instr.dest,Ram.set,idx,dim]
    omega
  let u := after m ins vs
  have keep (j) (hj : j < 54 ∨ 60 < j) : u j = m j :=
    after_fixed (by simp [ins,Fixed];omega) _ _
  obtain ⟨out,rr,he,fo⟩ := ordered_run (m := u) (f := 1) (k := k+k) (u := J.dim)
    (t := i) I r cap.reg.short (by omega) cap.reg.dim (by omega) le_rfl dim rfl rfl rfl
  have same (j) (hj : j < 54 ∨ 60 < j) := (fo _ hj).trans (keep _ hj)
  refine ⟨_,run_lift (.seq (block_run ok) rr) (by simp;omega),?_,
    ⟨fun _ _ hu => same _ (by omega),fun _ h => same _ (by unfold static header at h;omega)⟩,
    fun _ hi _ => same _ (by unfold header at ord;omega)⟩
  rw [he,Ordered,frame_sorted]
  exact ⟨fun h => h.2.1,fun h => ⟨one_ne_zero,h,fun _ => Fin.isLt _⟩⟩

end Word3.Rank.Deploy.Job
