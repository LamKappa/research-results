import RealT4.Coded
import RealT4.Layout

namespace RealT4.AP
open RealT4.Machine

/-- u is the announced binary size bound of the raw input fields. It is independent
of the data. All choices below are explicit short-word expressions. -/
def lim (u : ℕ) := 2^u
def depth (u : ℕ) := 10*u+10
def cap (u : ℕ) := 2^depth u - 1
def field (u : ℕ) := 5*u+1

theorem lim_pos (u : ℕ) : 0 < lim u := by unfold lim; positivity
theorem lim_pow (u k : ℕ) : lim u ^ k = 2^(u*k) := by simp [lim,pow_mul]
theorem roomy (u : ℕ) : 128 * lim u ^ 8 ≤ cap u := by
  have ht : 128 * lim u ^ 8 < 2^depth u := by
    rw [lim_pow,show 128=(2:ℕ)^7 by decide,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold depth; omega)
  unfold cap; omega

theorem space1 (u : ℕ) : 128 * lim u ≤ cap u := by
  have p : lim u ≤ lim u^8 := by
    simpa using Nat.pow_le_pow_right (lim_pos u) (show 1 ≤ 8 by decide)
  exact (Nat.mul_le_mul_left 128 p).trans (roomy u)

theorem fits_lim (u : ℕ) : lim u ≤ cap u := by have := space1 u; omega
theorem fits_u (u : ℕ) : u+1 ≤ cap u :=
  (show u+1 ≤ lim u from Nat.lt_two_pow_self).trans (fits_lim u)

theorem layout (u : ℕ) : Spec (cap u) (depth u) := by
  have h : depth u < 2^depth u := Nat.lt_two_pow_self
  have hl : depth u ≤ cap u := by unfold cap; omega
  have hi := space1 u
  have hp := lim_pos u
  exact ⟨by omega,hl,by unfold cap;omega⟩

theorem field_ok (u : ℕ) : field u+1 ≤ cap u := by
  apply Nat.le_trans _ (layout u).depth
  unfold depth field; omega

theorem field_radix (u : ℕ) : 2^(field u+1) ≤ cap u := by
  have he : (2:ℕ)^(field u+1) < 2^depth u :=
    Nat.pow_lt_pow_right (by decide) (by unfold field depth;omega)
  unfold cap; omega

/-- Bounds on raw input, with no degree information or annotated lists. -/
structure RawOK (u K : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) : Prop where
  kp : 0 < K
  ku : K ≤ lim u
  xl : X.length ≤ lim u
  yl : Y.length ≤ lim u
  ql : Q.length ≤ lim u
  xf : ∀ x ∈ X, x.1 ≤ lim u ∧ x.2.1 ≤ lim u ∧ x.2.2.1 < K ∧ x.2.2.2.natAbs ≤ lim u
  yf : ∀ y ∈ Y, y.1 ≤ lim u ∧ y.2.1 ≤ lim u ∧ y.2.2.natAbs ≤ lim u
  qf : ∀ q ∈ Q, q.1 ≤ lim u ∧ q.2 ≤ lim u

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem RawOK.tag_ok (s : RawOK u K X Y Q) {q : Query} (hq : q ∈ tag Q) :
    q.1 ≤ lim u ∧ q.2.1 ≤ lim u ∧ q.2.2 < lim u := by
  have he : bare q ∈ Q := tag_forget Q ▸ List.mem_map_of_mem hq
  exact ⟨(s.qf _ he).1,(s.qf _ he).2,(slot_lt hq).trans_le ((count_le _ _).trans s.ql)⟩

theorem RawOK.keys (s : RawOK u K X Y Q) (D : ℕ) :
    ∀ i ∈ names D Q, i ≤ cap u := by
  intro i hi
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
  exact (s.tag_ok (List.mem_filter.mp hq).1).1.trans (fits_lim u)

theorem RawOK.toInput (s : RawOK u K X Y Q) :
    InputOK (cap u) (((u,K),X,Y,Q)) := by
  simp only [ok_pair,ok_nat,ok_list,ok_int]
  have ht := fits_lim u
  refine ⟨⟨le_trans (Nat.le_succ _) (fits_u _),s.ku.trans ht⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,c,d⟩ := s.xf x hx
    exact ⟨a.trans ht,b.trans ht,c.le.trans (s.ku.trans ht),d.trans ht⟩
  · intro y hy
    obtain ⟨a,b,c⟩ := s.yf y hy
    exact ⟨a.trans ht,b.trans ht,c.trans ht⟩
  · exact fun q hq => ⟨(s.qf _ hq).1.trans ht,(s.qf _ hq).2.trans ht⟩

theorem band_volume (K : ℕ) (Q : List Ask) (g : Band D r Q) :
    2*Sphere.extra r*D*K ≤ 2*Q.length*K*slack Q.length^5 := by
  have he : r*D ≤ Q.length := (Nat.le_div_iff_mul_le g.pos).mp g.rows.le
  calc
    _ = 2*(r*D)*K*slack r^5 := by unfold Sphere.extra;ring
    _ ≤ 2*Q.length*K*slack Q.length^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
        (Nat.pow_le_pow_left (slack_mono g.r_le) _)

theorem volume_cap (s : RawOK u K X Y Q) (g : Band D r Q) :
    2*Sphere.extra r*D*K ≤ cap u := by
  have hq : 0 < Q.length := g.pos.trans_le g.le
  apply le_trans (band_volume K Q g)
  calc
    _ ≤ 2*lim u*lim u*(2*lim u)^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 s.ql) s.ku)
        (Nat.pow_le_pow_left ((Sphere.slack_upper hq).trans
          (Nat.mul_le_mul_left 2 s.ql)) _)
    _ = 64*lim u^7 := by ring
    _ ≤ 128*lim u^8 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (lim_pos _) (by decide))
    _ ≤ _ := roomy u

theorem RawOK.extra (s : RawOK u K X Y Q) (g : Band D r Q) :
    Sphere.extra r ≤ cap u := by
  have h₁ := Nat.le_mul_of_pos_right (2*Sphere.extra r) g.pos
  have h₂ := Nat.le_mul_of_pos_right (2*Sphere.extra r*D) s.kp
  have h₃ := volume_cap s g
  omega

theorem RawOK.field_fits (s : RawOK u K X Y Q) (D r : ℕ) :
    limit (bandX D r Q X) Y (bandQ D r Q) (lim u) < 2^field u := by
  have a := (x_length D r Q X).trans s.xl
  have b := (q_length D r Q).trans s.ql
  calc
    _ ≤ lim u * (lim u * (lim u * (lim u * lim u))) :=
      Nat.mul_le_mul a (Nat.mul_le_mul s.yl (Nat.mul_le_mul_right _ b))
    _ = lim u^5 := by ring
    _ < 2^field u := by
      rw [lim_pow]
      exact Nat.pow_lt_pow_right (by decide) (by unfold field;omega)

theorem RawOK.ready (s : RawOK u K X Y Q) (g : Band D r Q) :
    Ready (cap u) (depth u) (Sphere.extra r) D K (field u) (lim u)
      (bandX D r Q X) Y (bandQ D r Q) := by
  have ht := fits_lim u
  refine ⟨g.valid (fun x hx => (s.xf x hx).2.2.1),layout u,g.pos,s.kp,
    volume_cap s g,field_ok u,field_radix u,s.field_fits _ _,ht,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,_,rfl⟩ := x_mem.mp hx
    exact ⟨(s.xf p hp).2.1.trans ht,(s.xf p hp).2.2.2⟩
  · intro y hy
    obtain ⟨a,b,c⟩ := s.yf y hy
    exact ⟨a.trans ht,b.trans ht,c⟩
  · intro q hq
    obtain ⟨a,ha,_,rfl⟩ := q_mem.mp hq
    exact (s.tag_ok ha).2.1.trans ht

end RealT4.AP
