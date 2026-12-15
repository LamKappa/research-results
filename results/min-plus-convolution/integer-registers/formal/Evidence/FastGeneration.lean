import Evidence.FastChirp

/-! Refinement of the layer charge. Count the plan constructors,
their generated selectors, each product by a short scalar, generation
of the copy banks, and the fixed circuits. The bit price for short
operand arithmetic is applied separately by output. -/
namespace Evidence.Fast
open Net
variable {p s d n h : ℕ} {A B : Type}

/-- Doubles and selected additions, including the zero initialization. -/
def scaleSteps : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, c => scaleSteps k (c/2) + (if c%2=0 then 1 else 2)

theorem scale_steps (k c : ℕ) : scaleSteps k c ≤ 2*k+1 := by
  induction k generalizing c with
  | zero => exact le_rfl
  | succ k ih =>
    have := ih (c/2)
    rw [scaleSteps]; split <;> omega

/-- No empty rows or singleton loops of copies are needed by a nonempty
transform. Nonemptiness matters for the constant administrative cost. -/
def active : {A B : Type} → Net p A B → Prop
  | _, _, @Net.row _ _ B _ _ _ _ => 1 ≤ Fintype.card B
  | _, _, .seq a b => active a ∧ active b
  | _, _, @Net.copies _ _ _ I _ _ f => 2 ≤ Fintype.card I ∧ ∀ i, active (f i)
  | _, _, .prep f x g => active f ∧ active (g (f.short x))

/-- Each weighted term includes a selector, load, scalar visit and add,
plus the actual zeroing, doublings and selected additions. A field gate
can use the same budget. The final row unit accounts for the write. -/
def events : {A B : Type} → Net p A B → ℕ
  | _, _, @Net.row _ _ B _ _ k f =>
    1 + ∑ i : B, (1 + ∑ j : Fin k, (4+scaleSteps (p.log2+1) (f i j).2.val))
  | _, _, .seq a b => 1 + events a + events b
  | _, _, @Net.copies _ _ _ I _ _ f =>
    1 + Fintype.card I + ∑ i, events (f i)
  | _, _, .prep f x g => 1 + events f + events (g (f.short x))

theorem events_le (f : Net p A B) (hf : active f) :
    events f + 3 ≤ f.count * units p := by
  induction f with
  | @row X Y _ _ k f =>
    rw [active] at hf
    rw [events,count]
    have a : (∑ i : Y, (1 + ∑ j : Fin k, (4+scaleSteps (p.log2+1) (f i j).2.val))) ≤
        Fintype.card Y*(1+k*(4+(2*(p.log2+1)+1))) := by
      apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i : Y =>
        1+∑ j : Fin k, (4+scaleSteps (p.log2+1) (f i j).2.val))
        (g:=fun _ => 1+k*(4+(2*(p.log2+1)+1))) (by
          intro i _
          apply Nat.add_le_add_left
          simpa using Finset.sum_le_sum (s:=Finset.univ)
            (fun j _ => Nat.add_le_add_left (scale_steps (p.log2+1) (f i j).2.val) 4)))
      simp
    have he : 5+k*(4+(2*(p.log2+1)+1)) ≤ (3*k+1)*units p := by
      have ha := Nat.mul_le_mul_left k
        (show 4+(2*(p.log2+1)+1) ≤ units p by unfold units; omega)
      have hu : 5 ≤ units p := by unfold units; omega
      rw [Nat.add_mul,Nat.mul_assoc,one_mul]
      omega
    have hb := Nat.mul_le_mul_left (Fintype.card Y) he
    rw [Nat.mul_comm (3*k+1),Nat.mul_assoc]
    apply le_trans _ hb
    rw [Nat.mul_add] at a
    rw [Nat.mul_add]
    omega
  | seq a b i j =>
    rw [events,count,Nat.add_mul]
    have := i hf.1
    have := j hf.2
    omega
  | @copies X Y I _ _ f ih =>
    rw [active] at hf
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ih i (hf.2 i))
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      ← Finset.sum_mul] at h
    rw [events,count]
    have := hf.1
    omega
  | prep a x b i j =>
    rw [events,count,Nat.add_mul]
    have := i hf.1
    have := j _ hf.2
    omega

theorem butterfly_active [NeZero h] (d : ℕ) (w : ZMod h) :
    active (fwd p d w) ∧ active (bwd p d w) := by
  induction d generalizing w with
  | zero =>
    simp only [fwd,bwd,wire,active]
    exact ⟨Fintype.card_pos,Fintype.card_pos⟩
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (2*w)
    simp only [fwd,bwd,wire,mix,active]
    exact ⟨⟨Fintype.card_pos,⟨by simp, fun _ => a⟩,Fintype.card_pos⟩,
      ⟨Fintype.card_pos,⟨by simp,fun _ => b⟩,Fintype.card_pos⟩⟩

theorem kernel_active (d : ℕ) (y : Vec p (2^d)) : active (kernel p d y) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [kernel]
    split
    · simp only [direct,active,Fintype.card_fin]; exact Nat.add_pos_left (by positivity) _
    · rename_i hd
      have hb : 2 ≤ Fintype.card (Fin (2^order d)) := by
        rw [Fintype.card_fin,order,pow_succ]
        have : 0 < 2^halfLog d := by positivity
        omega
      have a := butterfly_active (p:=p) (order d) (2:ZMod (2^child d))
      simp only [level,front,middle,point,scatter,wrap,diff,wire,mix,join,active]
      refine ⟨⟨Fintype.card_pos,a.1⟩,⟨Fintype.card_pos,a.1⟩,
        ⟨⟨hb,?_⟩,Fintype.card_pos⟩,a.2,?_⟩
      · intro j
        exact ⟨Fintype.card_pos,ih _ (child_lt hd) _,Fintype.card_pos⟩
      · rw [Fintype.card_fin]; exact Nat.add_pos_left (by positivity) _

theorem plan_active (hs : 0<s) (ξ : ZMod p) : active (plan s ξ) := by
  simp only [plan,before,after,active,Fintype.card_fin]
  exact ⟨by change 0 < len s; unfold len; positivity,kernel_active _ _,hs⟩

theorem generation [NeZero p] (hs : 0<s) (ξ : ZMod p)
    (x : ℕ → ℤ) (y : ℕ → ZMod p) :
    let ticks := (events (plan s ξ)+3+10*(s+1)+10*len s)*64*(slots s p)^5
    ticks ≤ (wideRun s ξ x).ticks ∧ ticks ≤ (shortRun s ξ y).ticks ∧
    (wideRun s ξ x).ticks ≤ fee s p ∧ (shortRun s ξ y).ticks ≤ fee s p := by
  refine ⟨?_,?_,wide_ticks _ _ _,short_ticks _ _ _⟩
  · simp only [wideRun,output,(Net.evalZ_ok _ _).2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (events_le _ (plan_active hs ξ)) _) _))
  · simp only [shortRun,output,(Net.evalP_ok _ _).2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (events_le _ (plan_active hs ξ)) _) _))

end Evidence.Fast
