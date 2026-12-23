import Candidate.Simplex

namespace OnlineRTSP.Deterministic

/-- Offsets refer to the actual charge rows sorted by observation word.
    A zero request count means the choice must already be static. -/
structure Menu where
  ask : Nat
  addr : Nat

inductive Gate where
  | plain (q : Menu)
  | fork (single merged : Menu)

inductive Modes where
  | whole (m : Gate)
  | slack (small large : Gate)
  | work (light heavy large : Gate)

structure Target where
  slot : Nat
  trial : Nat
  initial : Nat
  price : Nat
  wide : Bool
  mode : Modes

def Gate.sound (w : Nat) : Gate → Bool
  | .plain q => decide (q.ask ≤ w)
  | .fork u v => decide (w < 3 ∧ u.ask ≤ w+1 ∧ v.ask ≤ w)

def Modes.sound (w fee : Nat) : Modes → Bool
  | .whole m => m.sound w
  | .slack a b => a.sound w && b.sound w
  | .work a b c => (fee == 0) && a.sound w && b.sound w && c.sound w

def ParamsOK (w hi den : Nat) (q : Target) : Bool :=
  decide (q.trial ≤ 200 ∧ 340 ≤ q.initial ∧ q.initial ≤ 800 ∧
     2*hi + den*(3*q.trial+2*q.initial) ≤ 2000*den ∧
    (q.price = 0 ∨ (0 < q.trial ∧ 150 < q.price ∧ q.price ≤ 2000))) &&
     q.mode.sound w q.price

def proportion (p : Target) := (p.trial:Rat)/1000
def basis (p : Target) := (p.initial:Rat)/1000
def penalty (p : Target) := (p.price:Rat)/100

def AllowedTarget (w : Nat) (x : Rat) (p : Target) :=
    0 ≤ proportion p ∧ proportion p ≤ 1/5 ∧ 34/100 ≤ basis p ∧ basis p ≤ 4/5 ∧
    x+3/2*proportion p+basis p ≤ 1 ∧
    (penalty p = 0 ∨ (0 < proportion p ∧ 3/2 < penalty p ∧ penalty p ≤ 20)) ∧
    p.mode.sound w p.price = true

def scaled (i den : Nat) : Rat := (i:Rat) / (1000*(den:Rat))

theorem params_sound {w hi den : Nat} {p : Target} (hd : 0 < den)
    (ok : ParamsOK w hi den p = true) {x : Rat} (hx : x ≤ scaled hi den) :
    AllowedTarget w x p := by
  simp only [ParamsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c,d,e⟩,m⟩ := ok
  have ca := Pricing.ncast_le a
  have cb := Pricing.ncast_le b
  have cc := Pricing.ncast_le c
  have cd := Pricing.ncast_le d
  have nd := Rat.natCast_pos.mpr hd
  have an := Rat.natCast_nonneg (a:=p.trial)
  have pos : 0 < 1000*(den:Rat) := by grind
  have hy := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt pos)
  rw [scaled,Rat.div_mul_cancel (Rat.ne_of_gt pos)] at hy
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at ca cb cc cd
  unfold AllowedTarget proportion basis penalty
  refine ⟨by grind,by grind,by grind,by grind,?_,?_,m⟩
  · apply Rat.le_of_mul_le_mul_right _ pos
    grind
  · rcases e with eq|⟨ta,lo,up⟩
    · left;rw [eq];grind
    · right
      have a := Rat.natCast_pos.mpr ta
      have b := Rat.natCast_lt_natCast.mpr lo
      have c := Rat.natCast_le_natCast.mpr up
      simp only [Rat.natCast_ofNat] at b c
      grind

/-- The binary decision over singleton status is determined by the
    group construction. "take" is independent of the later live readings. -/
def chosenMenu : Gate → Bool → Menu
  | .plain p,_ => p
  | .fork one _,true => one
  | .fork _ other,false => other

def countLimit (w : Nat) : Gate → Bool → Nat
  | .plain _,_ => w
  | .fork _ _,true => w+1
  | .fork _ _,false => w

theorem chosenMenu_spec {w : Nat} {g : Gate} (small : w ≤ 3) (h : g.sound w = true)
    (s : Bool) : (chosenMenu g s).ask ≤ countLimit w g s ∧ countLimit w g s ≤ 3 := by
  cases g <;> cases s <;> simp only [Gate.sound,decide_eq_true_eq,chosenMenu,countLimit] at * <;> omega

def modeAt (sigma A : Rat) : Modes → Nat × Gate
  | .whole p => (0,p)
  | .slack l h => if sigma ≤ 12/1000 then (1,l) else (2,h)
  | .work a b c =>
    if sigma ≤ 12/1000 then
      if A ≤ 2/100 then (3,a) else (4,b)
    else (2,c)

def Inside (mode : Nat) (sigma A : Rat) (fee : Nat) : Prop :=
  match mode with
  | 0 => True
  | 1 => sigma ≤ 12/1000
  | 2 => 12/1000 ≤ sigma
  | 3 => fee=0 ∧ sigma ≤ 12/1000 ∧ A ≤ 2/100
  | 4 => fee=0 ∧ sigma ≤ 12/1000 ∧ 2/100 ≤ A
  | _ => False

theorem modeAt_sound {w fee : Nat} {m : Modes} (ok : m.sound w fee = true)
    (sigma A : Rat) :
    Inside (modeAt sigma A m).1 sigma A fee ∧ (modeAt sigma A m).2.sound w = true := by
  cases m with
  | whole p => exact ⟨trivial,ok⟩
  | slack b c =>
    simp only [Modes.sound,Bool.and_eq_true] at ok
    simp only [modeAt]
    split <;> simp only [Inside] <;> grind
  | work a b c =>
    simp only [Modes.sound,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : sigma ≤ 12/1000
    · by_cases k : A ≤ 2/100 <;> simp [modeAt,h,k,Inside] <;> grind
    · simp [modeAt,h,Inside];grind

def wordsFrom : List Nat → Nat → List (List Nat)
  | _,0 => [[]]
  | slots,k+1 => [] :: slots.flatMap (fun i =>
      (wordsFrom (slots.erase i) k).map (i :: ·))

def scenarios (k : Nat) := wordsFrom (List.range k) k

def Reachable (k : Nat) (order : List Nat) :=
  order.Nodup ∧ ∀ i ∈ order, i < k

theorem in_words {slots positions : List Nat} (nd : positions.Nodup)
    (sub : positions ⊆ slots) {k : Nat} (len : positions.length ≤ k) :
    positions ∈ wordsFrom slots k := by
  induction positions generalizing slots k with
  | nil => cases k <;> simp [wordsFrom]
  | cons i is ih =>
    obtain ⟨no,nds⟩ := List.nodup_cons.mp nd
    have head := sub (List.mem_cons_self ..)
    have rest : is ⊆ slots.erase i := by
      intro j h
      have : j≠i := by grind
      exact (List.mem_erase_of_ne this).mpr (sub (.tail _ h))
    cases k with
    | zero => simp at len
    | succ k =>
      have claim := ih nds rest (k:=k) (by simp at len;exact len)
      rw [wordsFrom]
      exact .tail _ (List.mem_flatMap.mpr ⟨i,head,List.mem_map.mpr ⟨_,claim,rfl⟩⟩)

theorem reachable_covered {order : List Nat} {k} (h : Reachable k order) :
    order ∈ scenarios k := by
  have sub : order ⊆ List.range k := fun i hi => List.mem_range.mpr (h.2 i hi)
  have l := h.1.length_le_of_subset sub
  rw [List.length_range] at l
  exact in_words h.1 sub l

end OnlineRTSP.Deterministic
