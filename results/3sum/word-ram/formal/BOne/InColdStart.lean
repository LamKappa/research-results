import BOne.InSetupCost

/- Adapted from Word3/ColdStart.lean in the W1 proof. Fixed B1 layout and dimensions. -/

/-! One zero-start execution computes all original-key statistics,
compact lists, and the repeated-target map. It can
run inside a larger arena without reading the arena's bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}

def start (extra : ℕ) (c : Code) := Code.seq (.atom (.const 17 extra)) c

structure Startup (T : Rig κ p m k) (w : ℕ) where
  program : Code
  scratch : ℕ
  degree : ℕ
  work : ℕ
  storage : ℕ
  space : ∀ x : Data T w, tail x ≤ charge x.n x.n storage
  enough : ∀ x : Data T w, tail x ≤ limit x.n degree
  run : ∀ (x : Data T w) (s z : ℕ), scratch ≤ x.base → tail x ≤ s →
    s ≤ z → limit x.n degree ≤ z →
    ∃ y t, Run (x.inst.tape x.n) (inputWords x.n) s z (start x.base program) zero y t ∧
      t ≤ charge x.n x.n work ∧ Fits z y ∧ (live T w).ready x (device x.inst x.n s z) y

theorem cold (T : Rig κ p m k) (w : ℕ) : Nonempty (Startup T w) := by
  obtain ⟨p,a,q,c,run⟩ := assemble T w
  obtain ⟨r,hr⟩ := end_price T w
  let d := q+1+2*r
  have space (x : Data T w) : tail x ≤ limit x.n d :=
    (hr x).trans ((charge_word x.n _).trans (Entry.mono x.n (by unfold d;omega)))
  refine ⟨p,a,d,12+c+17+1,r,hr,space,?_⟩
  intro x s z ha hs hw hd
  let D := device x.inst x.n s z
  let m₀ := Ram.set zero 17 x.base
  have hb := (front_tail x).trans hs
  unfold front at hb
  have init : Run D.input D.length s z (.atom (.const 17 x.base)) zero m₀ 16 :=
    .atom (show 17 < s by omega) (show (x.base:ℤ).natAbs ≤ z by omega)
  have ok := init.safe (fun _ => Nat.zero_le _)
  have h : Init (source T w) x D m₀ a q :=
    ⟨⟨rfl,rfl,hs,set_same ..⟩,ha.trans (Nat.le_add_left ..),hb,hw,
       (Entry.mono x.n (by unfold d;omega : q ≤ d)).trans hd,ok⟩
  obtain ⟨u,t,actual,time,f,_,fields⟩ := run h
  exact ⟨u,_,.seq init actual,(Nat.add_le_add_right (Nat.add_le_add_left time 16) 1).trans
    (combined _ _ _ (tick_bound T w x)),actual.safe ok,f,fields⟩

theorem Startup.ticket (u : Startup T w) (x : Data T w) (h : u.scratch ≤ x.base) :
    ∃ y t, Run (x.inst.tape x.n) (inputWords x.n) (tail x) (limit x.n u.degree)
        (start x.base u.program) zero y t ∧
      t ≤ charge x.n x.n u.work ∧ tail x ≤ charge x.n x.n u.storage ∧
      Fits (limit x.n u.degree) y ∧ common x y := by
  obtain ⟨y,t,hr,ht,hf,_,ready⟩ :=
    u.run x (tail x) _ h le_rfl (u.enough x) le_rfl
  exact ⟨y,t,hr,ht,u.space x,hf,ready⟩

end BOne.Setup
