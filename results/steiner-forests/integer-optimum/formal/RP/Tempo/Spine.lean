import RP.Tempo.Wind
namespace Tempo.Stack
open Port Bin Cell

def active (p : Cmd) :=
  .pop data ⨟ save ⨟ .push todo false ⨟ .loop data .one pushHead ⨟ .pop data ⨟ back ⨟
  .loop todo .one (popHead p) ⨟ .pop todo ⨟ clearTmp

def sweep (p : Cmd) := Cmd.branch data .one
  (.pop data ⨟ save ⨟ .branch data .one (active p) clearTmp) .skip

theorem charge_in (f : Code) (x : Cell) : x.wire.length ≤ (f.run x).2 := by
  have h (z : Outcome) : x.wire.length ≤ (tick x z).2 := by simp only [tick,fee];omega
  cases f <;> rw [Code.run] <;> exact h _
theorem charge_out (f : Code) (x : Cell) : (f.run x).1.wire.length ≤ (f.run x).2 := by
  have h (z : Outcome) : (tick x z).1.wire.length ≤ (tick x z).2 := by simp only [tick,fee];omega
  cases f <;> rw [Code.run] <;> exact h _

def Models (f : Code) (p : Cmd) (K : ℕ) :=
  ∀ x, Processor p x (f.run x).1 (K*(f.run x).2)
variable {f : Code} {p : Cmd} {K : ℕ}

theorem carryOut (hp : Models f p K) (x b l : Cell) (A B P : Tape) :
    let z := walk f.run x b l
    Does (active p)
       (state ((node b l).wire++A) (x.wire++B) P)
       (state (z.1.wire++A) B P)
       ((K+22)*z.2 + 80 + 28*b.wire.length + 20*l.wire.length + 14*x.wire.length) := by
  have hw := forward l A (b.wire++(x.wire++B)) (false::P)
  have hb := backward hp (charge_in f) x b l A B (false::P)
  have end₁ := hw.finish rfl
  have end₂ := Prefix.finish hb rfl
  have hm := (unmark (b.wire++(l.wire++A)) (x.wire++B) P true).next
    ((save_ok b _ _ _).next ((remember _ _ _ false).next (end₁.next
      ((unmark _ _ _ false).next ((back_ok b _ _ _).next (end₂.next
        ((forget _ _ _ false).next (clear_ok x _ _ _))))))))
  simp only [wire,List.cons_append,List.append_assoc]
  exact hm.enlarge (by unfold price;omega)

theorem sweep_ok (hp : Models f p K) : Models (.scan f) (sweep p) (K+100) := by
  intro z A B P
  cases z with
  | tip =>
    have h : Does (sweep p) (state (tip.wire++A) B P) (state (tip.wire++A) B P) 2 :=
      Does.no (Does.byTime (.skip _)) rfl
    exact h.enlarge (by
      rw [Nat.add_mul]
      have h0 := charge_in (.scan f) tip
      rw [Cell.length] at h0
      omega)
  | node x t =>
    cases t with
    | tip =>
      have ht : Does (.branch data .one (active p) clearTmp)
          (state (tip.wire++A) (x.wire++B) P) (state (tip.wire++A) B P) (1+price x) :=
        (clear_ok ..).no rfl
      have h := (unmark (x.wire++(tip.wire++A)) B P true).next ((save_ok x _ _ _).next ht)
      have hb : Does (sweep p) _ _ _ := h.yes rfl
      rw [show (node x tip).wire++A=true::(x.wire++(tip.wire++A)) by
        simp [wire]]
      refine hb.enlarge ?_
      have h0 := charge_in (.scan f) (node x tip)
      rw [Nat.add_mul]
      simp only [wire,List.length_cons,List.length_append] at h0
      unfold price
      omega
    | node b l =>
      have ht := (carryOut hp x b l A B P).yes (q:=clearTmp) (i:=data) (g:=.one) rfl
      have h := (unmark (x.wire++((node b l).wire++A)) B P true).next
        ((save_ok x _ _ _).next ht)
      have hb : Does (sweep p) _ _ _ := h.yes rfl
      rw [show (node x (node b l)).wire++A=true::(x.wire++((node b l).wire++A)) by
        simp [wire]]
      refine hb.enlarge ?_
      change _ ≤ (K+100)*((walk f.run x b l).2+
        fee (node x (node b l)) (walk f.run x b l).1)
      simp only [price,fee,wire,List.length_cons,List.length_append,Nat.add_mul,Nat.mul_add]
      omega
end Tempo.Stack
