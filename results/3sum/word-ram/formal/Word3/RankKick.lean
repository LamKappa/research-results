import Word3.RankEvaluators

/-! The menu's first occurrence is exactly the zero map, so an ordinary
candidate pass at ordinal zero also computes the current partition's A
and B scores. The program uses no preloaded reference score. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam Packed FieldRam
variable {p k a b c s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

theorem first_row (J : Job p k) : J.row 0 = 0 := by
  have zero (n : ℕ) : unpack p n 0 = 0 := by funext i;simp [unpack,digit]
  have mul (n : ℕ) (b : Dig p n) : extMul b 0 0 = 0 := by simp [extMul]
  apply LinearMap.ext
  intro v
  simp only [row,atRow,Nat.zero_div,Nat.zero_mod,zero,menu,wordRows,LinearMap.coe_mk,
    AddHom.coe_mk,coefficient,Function.iterate_fixed (mul _ _),Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,LinearMap.zero_apply]

theorem first_in (J : Job p k) : 0 < J.H := Nat.pow_pos (Nat.pow_pos hp.out.pos)

theorem same_refines (P : Plan p J.dim a b) : P.Refines P (J.row 0) := by
  intro x y
  simp [first_row]

omit hp in
theorem Valid.sizes (valid : J.Valid) : J.D.Sizes J.n :=
  signed_sizes valid.admissible J.q

theorem Valid.project (valid : J.Valid) : J.D.Valid := by
  have := valid.base
  have := valid.prime
  exact signed_valid valid.admissible (by omega) (by omega) valid.count.hi J.q

theorem count_bound (reg : J.Regions s w) : J.H ≤ w := by
  have := reg.height
  have := reg.digitsAddr
  have := reg.order
  omega

def kickoff (k : ℕ) : List Instr :=
  [.copy 5 (header k+27),.const 6 0,.const 7 1,
   .copy 8 11,.copy 9 12,.copy 10 13]

theorem kickoff_run (I : Store) (r : ℕ) (reg : J.Regions s w)
    (R : Checks (Index p J.dim (2*k))) (height : m (header k+27) = J.H)
    (cache : Cached m R.first.before R.second.before R.third.before)
    (fit : Word3.Ram.Fits w m) :
    ∃ u, Run I r s w (block (kickoff k)) m u 103 ∧
      Header (menuContext p J.dim (2*k) R (J.resident m)) 0 u := by
  have ord := reg.order
  have hm := count_bound reg
  obtain ⟨ha,hb,hc⟩ := cache
  let vs : List ℤ := [J.H,0,1,R.first.before,R.second.before,R.third.before]
  have ok : Ready I r s w m (kickoff k) vs := by
    have h₁ := fit 11
    have h₂ := fit 12
    have h₃ := fit 13
    simp only [ha,hb,hc,Int.natAbs_natCast] at h₁ h₂ h₃
    simp [Ready,kickoff,vs,Instr.access,Instr.value,Instr.dest,Ram.set,height,ha,hb,hc]
    omega
  refine ⟨_,block_run ok,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rfl
  intro i hi
  unfold static header at hi
  exact after_fixed (by simp [kickoff,Fixed];omega) _ _

end Word3.Rank.Deploy.Job
