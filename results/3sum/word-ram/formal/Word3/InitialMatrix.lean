import Word3.PrepareBounds
import Word3.WordLimit

/-! A matrix construction from a zero store and the original input
ports. Includes every integer score comparison, address and branch. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Prepare
open Ram Rank.Deploy Probe.Axes
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

def resident (n : ℕ) := (160+rankOrder)*(n+2)
def boot (B : ℕ) (c : Code) := Code.seq (.atom (.const 9 B)) c

theorem resident_small (n : ℕ) : resident n ≤ limit n (160+rankOrder+1) := by
  unfold limit resident
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (fixed (size_two _) _)

theorem initialized (T : Routes.Kit κ p m k) (w : ℕ) :
    ∃ (c : Code) (d cap offset bound : ℕ), ∀ n, bound ≤ n → ∀ x, Admissible x n κ w →
      let M := blocks m k n
      let R := candidate T.block M
      c.size ≤ limit n d ∧ resident n ≤ limit n d ∧ inputWords n ≤ limit n d ∧
      Fits (limit n d) (x.tape n) ∧ Orbit.Shifts.Simultaneous T.block.design R ∧
      ∃ out t, Run (x.tape n) (inputWords n) (resident n) (limit n d) c zero out t ∧
        t ≤ cap * (n+2) ∧ out 9 = offset ∧
        Schedule.Stored (Relocate.view offset out) (matrix rankOrder n x) R := by
  obtain ⟨prog,stop,q,k',run⟩ := schedule T w
  let off := stop+10
  let c := boot off prog
  let d := Entry.degree κ w + q + c.size + (160+rankOrder+1)
  refine ⟨c,d,2*Scale.factor k'+17,off,Scale.cutoff κ m k+off,?_⟩
  intro n hn x hx
  let u : Data T w := ⟨n,x,by omega,hx,off,by omega⟩
  have hw := (resident_small n).trans (Entry.mono n (by unfold d;omega : 160+rankOrder+1 ≤ d))
  have hz : 9 < resident n := by
    unfold resident
    have := Nat.mul_le_mul_right (n+2) (show 160 ≤ 160+rankOrder by omega)
    omega
  have hs : off ≤ resident n := (show off ≤ n+2 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hoff := hs.trans hw
  have booted : Run (x.tape n) (inputWords n) (resident n) (limit n d)
      (.atom (.const 9 off)) zero (set zero 9 off) 16 :=
    .atom hz (show (off:ℤ).natAbs ≤ limit n d by simpa)
  have ins := Entry.original hx (by unfold d;omega : Entry.degree κ w ≤ d)
  have r : Init (ctx T w) u (device x n (resident n) (limit n d)) (set zero 9 off) stop q :=
    ⟨⟨rfl,rfl,u.area,set_same ..⟩,show stop ≤ stop+10 by omega,
      hs,hw,Entry.mono n (by unfold d;omega),
      booted.safe (fun _ => Nat.zero_le _)⟩
  obtain ⟨z,t,actual,ht,hz',_,ready⟩ := run r
  have hc := (Entry.fixed_le n c.size).trans (Entry.mono n (by unfold d;omega : c.size ≤ d))
  refine ⟨hc,hw,ins.2,ins.1,candidate_ok _ _,z,_,.seq booted actual,?_,
    hz'.base,u.local_matrix ready⟩
  have h := ht.trans (u.price k')
  change t ≤ 2*Scale.factor k'*n at h
  rw [Nat.add_mul,Nat.mul_add]
  omega

end Word3.Prepare
