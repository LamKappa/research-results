import Evidence.Store

/-! Microprogram accounting for the operations on unbounded integers.
One block step includes the loop guard and constant-arity accesses.
Ordinary fields and addressing are priced separately in Band.visit. -/
namespace Evidence.Register
open MinPlus

def shift : ℕ → ℤ → Run ℤ
  | 0,x => ⟨x,1⟩
  | k+1,x =>
    let r := shift k x
    ⟨r.val+r.val,r.cost+1⟩

theorem shift_spec (k : ℕ) (x : ℤ) :
    (shift k x).val = twice k x ∧ (shift k x).cost = k+1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [shift,twice,ih.1,ih.2,and_self]

def cutoff (b : ℕ) : ℕ → Run (ℤ × ℤ)
  | 0 => ⟨(1,0),2⟩
  | l+1 =>
    let a := cutoff b l
    let x := shift b a.val.1
    ⟨(x.val+x.val,a.val.2+x.val),a.cost+x.cost+2⟩

theorem cutoff_spec (b l : ℕ) :
    (cutoff b l).val = targets b l ∧ (cutoff b l).cost = 2+l*(b+3) := by
  induction l with
  | zero => simp [cutoff,targets]
  | succ l ih =>
    simp only [cutoff,targets,(shift_spec _ _).1,(shift_spec _ _).2,ih.1,ih.2,Nat.succ_mul]
    exact ⟨True.intro,by omega⟩

def gatherBits (H x : ℤ) : ℕ → Run (ℕ × ℤ)
  | 0 => ⟨(0,x),1⟩
  | k+1 =>
    let r := gatherBits H x k
    let z := r.val.2+r.val.2
    let a := r.val.1+r.val.1
    if z<H then ⟨(a,z),r.cost+3⟩ else ⟨(a+1,z-H),r.cost+5⟩

theorem bits_spec (H x : ℤ) (k : ℕ) :
    (gatherBits H x k).val = takeBits H x k ∧ (gatherBits H x k).cost ≤ 1+5*k := by
  induction k with
  | zero => exact ⟨rfl,by simp [gatherBits]⟩
  | succ k ih =>
    simp only [gatherBits,takeBits,ih.1]
    split <;> exact ⟨rfl,by dsimp only; omega⟩

def stream (k bias : ℕ) (H : ℤ) : ℕ → ℤ → Run (List ℤ)
  | 0,_ => ⟨[],1⟩
  | l+1,r =>
    let z := gatherBits H r k
    let d := stream k bias H l z.val.2
    ⟨((z.val.1 : ℤ)-bias)::d.val,z.cost+d.cost+3⟩

theorem stream_spec (k bias : ℕ) (H : ℤ) (l : ℕ) (x : ℤ) :
    (stream k bias H l x).val = peel k bias H l x ∧
    (stream k bias H l x).cost ≤ 1+l*(4+5*k) := by
  induction l generalizing x with
  | zero => simp [stream,peel]
  | succ l ih =>
    obtain ⟨he,hc⟩ := bits_spec H x k
    obtain ⟨ha,hb⟩ := ih (takeBits H x k).2
    simp only [stream,peel,he,ha,Nat.succ_mul l]
    exact ⟨True.intro,by omega⟩

def decoded (b l : ℕ) (x : ℤ) : Run (Array ℤ) :=
  let z := cutoff b l
  let v := stream (b+1) (2^b) z.val.1 l (x+z.val.2)
  ⟨v.val.reverse.toArray,z.cost+v.cost+2*l+b+6⟩

theorem decoded_ok (b l : ℕ) (x : ℤ) :
    (decoded b l x).val = (unpack b l x).toArray ∧
    (decoded b l x).cost ≤ decodeSteps b l := by
  have h := cutoff_spec b l
  have a := stream_spec (b+1) (2^b) (targets b l).1 l (x+(targets b l).2)
  simp only [decoded,unpack,h.1,h.2,a.1,decodeSteps]
  exact ⟨True.intro,by nlinarith only [a.2,Nat.zero_le l,Nat.zero_le (l*b)]⟩

end Evidence.Register

namespace Evidence.Register
open MinPlus

def ladder (k : ℕ) : ℕ → Run (ℤ × Array ℤ)
  | 0 => ⟨(1,#[]),2⟩
  | n+1 =>
    let v := ladder k n
    let r := shift k v.val.1
    ⟨(r.val,v.val.2.push v.val.1),v.cost+r.cost+3⟩

theorem ladder_ok (k n : ℕ) :
    (ladder k n).val = Band.powers k n ∧ (ladder k n).cost = 2+n*(k+4) := by
  induction n with
  | zero => simp [ladder,Band.powers]
  | succ n ih =>
    simp only [ladder,Band.powers,ih.1,ih.2,(shift_spec _ _).1,(shift_spec _ _).2,Nat.succ_mul]
    exact ⟨True.intro,by omega⟩

def chain (k : ℕ) (v : ℕ → ℤ) : List ℕ → Run ℤ
  | [] => ⟨0,1⟩
  | i::l =>
    let z := chain k v l
    let w := shift k z.val
    ⟨w.val+v i,z.cost+w.cost+3⟩

theorem chain_ok (k : ℕ) (v : ℕ → ℤ) (l : List ℕ) :
    (chain k v l).val = l.foldr (fun i z => twice k z+v i) 0 ∧
    (chain k v l).cost = 1+l.length*(k+4) := by
  induction l with
  | nil => simp [chain]
  | cons i l ih =>
    simp only [chain,List.foldr_cons,ih.1,ih.2,(shift_spec _ _).1,(shift_spec _ _).2,
      List.length_cons,Nat.succ_mul]
    exact ⟨True.intro,by omega⟩

theorem chain_range (k s : ℕ) (v : ℕ → ℤ) :
    (chain k v (List.range s)).val = horner k v s ∧
    (chain k v (List.range s)).cost = 1+s*(k+4) := by
  simpa only [horner,List.length_range] using chain_ok k v (List.range s)

end Evidence.Register
