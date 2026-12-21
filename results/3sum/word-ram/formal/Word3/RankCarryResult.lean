import Word3.RankCarryLoop

/-!
Run all projection passes from zero working memory. With the skip client
each row array is transient, except for the last carry. Trace links all
intermediate arrays to the same execution. A consuming algorithm needs a
separate Processes proof, as required by with_consumer.
-/

namespace Word3.Rank.AllCarries
open Word3.Ram Word3.Carry Raw
variable {p b κ K s w n d h i t : ℕ} [hp : Fact p.Prime] {x : Instance} {m u : Store}

theorem tail_view (d i : ℕ) (m : Store) : Relocate.view 5 (updated d i m) = Relocate.view 5 m := by
  funext j
  exact (set_ne _ _ (show 5+j ≠ 2 by omega)).trans
    (set_ne _ _ (show 5+j ≠ 3 by omega))

theorem Trace.final_rows (hist : Trace x p b κ K n d s w .skip i m u t) (hi : i < 2^d) :
    PositionRows p b (n^κ) K x (patternOf d (2^d-1)) (Relocate.view 5 u) := by
  induction hist with
  | done _ => omega
  | @step j m a v z t₁ t₂ t hj hm proj seen proc hv advance rest ih =>
    by_cases h : j+1 < 2^d
    · exact ih h
    have he : 2^d-1 = j := by omega
    have hend : ∀ {k r q t}, Trace x p b κ K n d s w .skip k r q t →
        k = 2^d → q = r := by
      intro k r q t tr hk
      cases tr with
      | done => rfl
      | step h' => omega
    have hz : z = updated d j v := hend rest (by omega)
    cases proc
    rw [hz,tail_view,he]
    exact seen.rows

def magnitude (p b κ K : ℕ) [Fact p.Prime] :=
  max (wordFactor p b κ K + 4) (Nat.clog 2 (program p b κ K .skip).size)

theorem lift_bounds (hx : Admissible x n κ h) (hb : 2 ≤ b) (hc : Count b (4*n^κ) d)
    (p K : ℕ) [Fact p.Prime] :
    let W := (n+2)^magnitude p b κ K
    17 ≤ stopAt p K d x ∧ stopAt p K d x ≤ W ∧
      (n+2)^wordFactor p b κ K ≤ W ∧ 2^d ≤ W ∧ (program p b κ K .skip).size ≤ W ∧
      stopAt p K d x ≤ 5 + statedTime p b κ K n := by
  let S := fullSpace p (d+1) K (Raw.total x)
  let W := (n+2)^magnitude p b κ K
  let W₀ := (n+2)^wordFactor p b κ K
  have hB : 2 ≤ n+2 := by omega
  have hs : S ≤ statedTime p b κ K n :=
    (resources p b κ K d (total_le hx)).2.1.trans (polylog_bound p K hb hc)
  have hs' : S ≤ W₀ := hs.trans (short_time _ _ _ _ _)
  have hW₀ : 1 ≤ W₀ := Scalar.power_one hB _
  have hW : W₀*16 ≤ W := by
    have he : wordFactor p b κ K + 4 ≤ magnitude p b κ K := le_max_left _ _
    apply le_trans _ (Scalar.power_mono hB he)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 4)
  have hS : 17 ≤ S := (Nat.le_add_right 17 (Raw.address p K).span).trans
    ((Nat.le_succ _).trans (le_max_left _ _))
  have hbit : 2^d ≤ W₀ := by
    rcases hc.lo with h|h
    · rw [h,pow_zero]
      exact hW₀
    · exact (Nat.pow_le_pow_left hb d).trans (h.trans (short_inputs p K hb hc (fun _ => false)).1)
  have hcode : (program p b κ K .skip).size ≤ W :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      ((Nat.pow_le_pow_left hB _).trans (Scalar.power_mono hB (le_max_right _ _)))
  change 17 ≤ 5+S ∧ 5+S ≤ W ∧ W₀ ≤ W ∧ 2^d ≤ W ∧ _ ≤ W ∧ 5+S ≤ _
  exact ⟨by omega,by omega,by omega,by omega,hcode,by omega⟩

theorem skip_client (x : Instance) (p b κ K n d s w : ℕ) [Fact p.Prime] :
    Processes x p b κ K n d s w .skip 1 (fun _ _ => True) :=
  fun _ _ _ _ _ _ seen => ⟨_,_,.skip,le_rfl,seen.index,trivial⟩

theorem project_all (p K : ℕ) [Fact p.Prime] (hx : Admissible x n κ h) (hb : 2 ≤ b)
    (hprime : 4*b < p) :
    let d := digitIndex n κ b
    let S := stopAt p K d x
    let W := (n+2)^magnitude p b κ K
    ∃ v out t, Run (x.tape n) (inputWords n) S W (begin b κ) Word3.zero v (17*κ+74*d+247) ∧
      Trace x p b κ K n d S W .skip 0 v out t ∧
      Run (x.tape n) (inputWords n) S W (program p b κ K .skip) Word3.zero out (17*κ+74*d+247+t+1) ∧
      17*κ+74*d+247+t+1 ≤ time p b κ K n d 1 ∧
      S ≤ 5+statedTime p b κ K n ∧ S ≤ W ∧ inputWords n ≤ W ∧
      (program p b κ K .skip).size ≤ W ∧ Fits W out ∧
      PositionRows p b (n^κ) K x (patternOf d (2^d-1)) (Relocate.view 5 out) := by
  let d := digitIndex n κ b
  let S := stopAt p K d x
  let W := (n+2)^magnitude p b κ K
  have hc := digit_count hb n κ
  obtain ⟨hreg,hspace,hwidth,hbits,hcode,hS⟩ := lift_bounds hx hb hc p K
  have init : Init p b κ K n d S W x :=
    ⟨hb,hprime,hc,hreg,le_rfl,hspace,hwidth,hbits⟩
  obtain ⟨v,out,t,start,hist,run,ht,_⟩ :=
    with_consumer (m := Word3.zero) hx init (skip_client x p b κ K n d S W)
      (fun _ _ _ => trivial)
  have hr := (short_inputs p K hb hc (fun _ => false)).2.2.trans hwidth
  have fits : Fits W Word3.zero := fun _ => Nat.zero_le _
  exact ⟨v,out,t,start,hist,run,ht,hS,hspace,hr,hcode,run.safe fits,
    hist.final_rows (Nat.two_pow_pos _)⟩

end Word3.Rank.AllCarries
