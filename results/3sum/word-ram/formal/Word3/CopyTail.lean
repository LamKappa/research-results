import Word3.Loop
import Word3.Contract

/-! Output serialization. Register 0 contains the length; register 1
an address beyond the output region. Six extra source words allow the
same program to cover lengths zero through five. No implicit array copy
is included in the answer predicate. -/
namespace Word3.Copy
open Ram

def temp : Temp := ⟨2,6⟩
def dst : Term := .op .add (.reg 0) (.constant 6)
def fetch : Term := .mem (.op .add (.reg 1) dst)
def body := temp.store dst fetch
def part := temp.down 0 (.reg 0) body

structure Parts (d : Device) (src len : Nat) (data : Store) (k : Nat) (m : Store) : Prop where
  left : m 0 = (k:Int)
  addr : m 1 = (src:Int)
  orig : ∀ i < len+6, m (src+i) = data i
  sent : ∀ i, k ≤ i → i < len → m (6+i) = data (6+i)

structure Room (d : Device) (src len : Nat) (data : Store) : Prop where
  above : len+6 ≤ src
  bound : src+(len+6) ≤ d.words
  wide : d.words ≤ d.limit
  safe : ∀ i < len+6, (data i).natAbs ≤ d.limit

variable {d : Device} {src len k : Nat} {m data : Store}

theorem one (room : Room d src len data) (hk : k < len) (hm : Parts d src len data (k+1) m) :
    temp.Ends d body (Ram.set m 0 (k:Int)) 200 (Parts d src len data k) := by
  let n := Ram.set m 0 (k:Int)
  obtain ⟨hs,hb,hw,hv⟩ := room
  have f := hm.addr
  have hd : dst.val d.input n = ((6+k:Nat):Int) := by
    simp [dst,Term.val,Op.eval,n]; omega
  have rf : dst.Ready d n temp.lo temp.hi := by
    simp [dst,Term.Ready,Term.External,temp,Term.val,Op.eval,n]; omega
  have ha : Term.val d.input n (.op .add (.reg 1) dst) = ((src+(6+k):Nat):Int) := by
    rw [Term.val,hd,Term.val,Op.eval]
    simp [n,Ram.set,f]
  have hr : n (src+(6+k)) = data (6+k) := by
    simp [n,Ram.set,hm.orig _ (show 6+k<len+6 by omega)]
  have read : fetch.val d.input n = data (6+k) := by
    unfold fetch
    rw [Term.val,ha,Int.toNat_natCast,hr]
  have r : fetch.Ready d n temp.lo temp.hi := by
    unfold fetch
    rw [Term.Ready,ha,Int.toNat_natCast,hr]
    refine ⟨?_, ⟨by omega,by omega⟩, .inr (by simp [temp];omega), hv _ (by omega)⟩
    rw [Term.Ready, Term.val,hd,Op.eval]
    exact ⟨by simp [Term.Ready,n,Ram.set,temp,Term.External,f]; omega,rf,by simp [n,Ram.set,f]; omega⟩
  have z := temp.store_ok rf r (by simp [dst,fetch,Temp.span,temp,Term.height];omega)
    (by rw [hd]; exact ⟨by omega,by omega⟩)
  rw [hd,read,Int.toNat_natCast] at z
  apply (z.le (show dst.charge + fetch.charge + 18 ≤ 200 by decide)).ends
  constructor
  · simp [Ram.set,n];omega
  · simp [Ram.set,n,f];omega
  · intro i hi
    have hh := hm.orig i hi
    have hne : src+i ≠ 6+k := by omega
    have ho : src+i ≠ 0 := by omega
    simp only [Ram.set,n,ite_eq_right hne,ite_eq_right ho,hh]
  · intro i hi hit
    by_cases h : i=k
    · subst i; simp
    · have hh := hm.sent i (by omega) hit
      simp [Ram.set,n,h,hh]

theorem all_high (room : Room d src len data) (h0 : m 0 = (len:Int))
    (h1 : m 1 = (src:Int)) (init : ∀ i < len+6, m (src+i) = data i) :
    Achieves d part m (37+288*len) fun n => n 1 = (src:Int) ∧
      (∀ i < len+6,n (src+i) = data i) ∧ (∀ i < len,n (6+i) = data (6+i)) := by
  have hb := room.above
  have hw := room.bound
  have hd := room.wide
  have hreg : Term.Ready d m temp.lo temp.hi (.reg 0) := by
    simp [Term.Ready,temp,Term.External,h0]; omega
  have start : Parts d src len data len (Ram.set m 0 len) := by
    refine ⟨set_same ..,by simp [Ram.set,h1],?_,by intros; omega⟩
    intro i hi
    simp [Ram.set,init _ hi];omega
  have ok := temp.down_ok (j:=len) (i:=0) (t:=200)
    (by omega) (by simp [temp,Temp.visible,Term.External])
    (by simp [temp,Temp.span];omega) hreg (by simp [temp,Temp.span,Term.height];omega)
    h0 start (fun _ _ h => h.left) (fun _ hk _ hm => one room hk hm)
  apply ok.exec.imp
  rintro y ⟨x,hx,fr⟩
  refine ⟨(fr 1 (.inl (by decide))).trans hx.addr,?_,?_⟩
  · intro i hi
    exact (fr _ (.inr (by unfold temp; dsimp; omega))).trans (hx.orig _ hi)
  · exact fun i hi => (fr _ (.inr (by simp [temp]))).trans (hx.sent _ (Nat.zero_le _) hi)

end Word3.Copy
