import Candidate.Offline2087.FiniteLP

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

abbrev Form (E : Type) := List (E × Rat)
abbrev Row (E : Type) := Form E × Rat

variable {E : Type}
def act (f : Form E) (x : Vec E) := sumOn f (fun v => v.2*x v.1)
def holds (p : List (Row E)) (x : Vec E) := ∀ a ∈ p, act a.1 x ≤ a.2
def money (r : Row E) := r.2::r.1.map Prod.snd
def coin (r : Row E) := Flow.common id (money r)
def ok (l : List E) (B : Nat) (p : List (Row E)) (x : Vec E) :=
  (∀ i ∈ l, 0 ≤ x i ∧ x i ≤ (B:Rat)) ∧ holds p x

theorem coin_pos (r : Row E) : 0 < (coin r:Rat) := Rat.natCast_pos.mpr (Flow.common_positive ..)
theorem coin_int (r : Row E) {t : Rat} (m : t ∈ money r) :
    ∃ z : Int, (coin r:Rat)*t=(z:Rat) := Flow.scaled_entry id m

theorem act_append (a b : Form E) (x : Vec E) : act (a++b) x=act a x+act b x :=
  sum_append ..

variable [DecidableEq E]

def coeff (f : Form E) (i : E) := sumOn f (fun v => if v.1=i then v.2 else 0)
def encodeRow (r : Row E) : Plane E :=
  ⟨fun v => ((coin r:Rat)*coeff r.1 v).floor, ((coin r:Rat)*r.2).floor⟩

theorem dense (l : List E) (full : ∀ v, v ∈ l) (nd : l.Nodup) (f : Form E) (x : Vec E) :
    dot l (coeff f) x=act f x := by
  unfold dot coeff act
  simp only [←sum_scale]
  rw [commute l f (fun i v => (if v.1=i then v.2 else 0)*x i)]
  apply sumOn_congr;intro v _
  rw [←Payment.sum_one nd (full v.1) (fun i => v.2*x i)]
  apply sumOn_congr;intro i _
  split <;> grind

theorem integral_sum {A : Type} (l : List A) (f : A → Rat) (w : Rat)
    (int : ∀ a ∈ l, ∃ z : Int, w*f a=(z:Rat)) :
    ∃ z : Int, w*sumOn l f=(z:Rat) := by
  induction l with
  | nil => exact ⟨0,by change w*0=(↑(0:Int):Rat);rw [Rat.mul_zero,Rat.intCast_zero]⟩
  | cons a l ih =>
    obtain ⟨k,e⟩ := int a (.head _)
    obtain ⟨q,h⟩ := ih (fun b m => int b (.tail _ m))
    refine ⟨k+q,?_⟩
    change w*(f a+sumOn l f) = _
    rw [Rat.mul_add,e,h,Rat.intCast_add]

theorem encode_coeff (r : Row E) (i : E) :
    normal (encodeRow r) i=(coin r:Rat)*coeff r.1 i := by
  have z : ∃ k : Int, (coin r:Rat)*coeff r.1 i=(k:Rat) := by
    apply integral_sum;intro a m;split
    · exact coin_int _ (.tail _ (List.mem_map.mpr ⟨a,m,rfl⟩))
    · exact ⟨0,by rw [Rat.mul_zero,Rat.intCast_zero]⟩
  obtain ⟨t,h⟩ := z
  change (((coin r:Rat)*coeff r.1 i).floor:Rat)=_
  rw [h,Rat.floor_intCast]

theorem encode_limit (r : Row E) : ((encodeRow r).limit:Rat)=(coin r:Rat)*r.2 := by
  obtain ⟨t,h⟩ := coin_int r (t:=r.2) (.head _)
  change (((coin r:Rat)*r.2).floor:Rat)=_
  rw [h,Rat.floor_intCast]

theorem encoded_iff (l : List E) (full : ∀ v, v ∈ l) (nd : l.Nodup) (r : Row E) (x : Vec E) :
    value l x (encodeRow r) ≤ ((encodeRow r).limit:Rat) ↔ act r.1 x ≤ r.2 := by
  have t : normal (encodeRow r)=scale (coin r:Rat) (coeff r.1) := funext (encode_coeff r)
  rw [value,t,encode_limit,dot_swap,dot_scale,dot_swap,dense l full nd]
  exact ⟨fun h => Rat.le_of_mul_le_mul_left h (coin_pos _),
    fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (coin_pos _))⟩

theorem system_iff (l : List E) (full : ∀ v, v ∈ l) (nd : l.Nodup)
    (B : Nat) (p : List (Row E)) (x : Vec E) :
    valid l (boxed l B (p.map encodeRow)) x ↔ ok l B p x := by
  rw [rectangular nd,ok]
  apply and_congr Iff.rfl
  simp only [valid,holds,List.forall_mem_map,encoded_iff l full nd]

def solveRows (l : List E) (seed : E) (B : Nat) (p : List (Row E)) :=
  find l seed B (p.map encodeRow)

theorem solveRows_spec (l : List E) (full : ∀ v, v ∈ l) (nd : l.Nodup)
    (seed : E) (B : Nat) (p : List (Row E)) :
    match solveRows l seed B p with
    | none => ¬ ∃ x, ok l B p x
    | some t => ok l B p (Stored.lookup 0 t) := by
  have t := find_spec full nd seed B (p.map encodeRow)
  unfold solveRows
  cases h : find l seed B (p.map encodeRow) with
  | none =>
    rw [h] at t
    rintro ⟨x,k⟩
    exact t ⟨x,(system_iff l full nd _ _ _).mpr k⟩
  | some a =>
    rw [h] at t
    exact (system_iff l full nd _ _ _).mp t.1
end Offline2087.LP
