import RP.Tempo.Emulate
namespace Tempo.Bin
open Cell Function

def chunks : ℕ → Word → List Word
  | 0,_ => []
  | n+1,w => if w=[] then [] else first w::chunks n (rest w)

def chop (p : Word × List Word) :=
  if p.1=[] then p else (rest p.1,first p.1::p.2)

theorem progress (p : Word × List Word) : length (chop p) ≤ length p := by
  unfold chop
  split
  · exact le_rfl
  next hn =>
    have he : length (first p.1) + length (rest p.1) = length p.1.tail := by
      rw [← lengthAppend,first,rest,List.take_append_drop]
    have hg : 1+length p.1.tail ≤ length p.1 := by
      cases ht : p.1 with
      | nil => contradiction
      | cons a t => simp only [List.tail_cons,lengthCons];omega
    rw [lengthPair,lengthCons]
    change _ ≤ 1+length p.1+length p.2
    omega

theorem chop_paid (p : Word × List Word) (n : ℕ) :
    length (chop^[n] p) ≤ length p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply'];exact (progress _).trans ih

theorem unpack (n : ℕ) (w : Word) (s : List Word) :
    (chop^[n] (w,s)).2.reverse=s.reverse++chunks n w := by
  induction n generalizing w s with
  | zero => simp [chunks]
  | succ n ih =>
    rw [Function.iterate_succ_apply,chunks]
    by_cases e : w=[]
    · subst w
      have hz : chunks n []=[] := by cases n <;> simp [chunks]
      simp only [chop,ite_true,ih,hz]
    simp [chop,e,ih]

variable {I : Type} {x : I → Cell} {l : I → Word}

theorem Easy.cutWords (hl : Easy x l) :
    Easy x (fun i => chunks (l i).length (l i)) := by
  have h0 := hl.pair (Easy.const _ ([] : List Word))
  have he := hl.orbit (f:=fun _ => chop) h0 h0.bound (fun _ _ _ => chop_paid ..)
    (fun _ _ ht => ht.fst.empty.ite ht (ht.fst.nextField.pair (ht.fst.firstField.cons ht.snd)))
  exact he.snd.reverse.post fun _ => (unpack _ _ []).trans (by simp)

theorem rear {α : Type} {a : α} {t r : List α} (h : t <:+ a::r) :
    t=a::r ∨ t <:+ r := by
  obtain ⟨l,e⟩ := h
  cases l with
  | nil => exact .inl e
  | cons b l => exact .inr ⟨l,(List.cons.inj e).2⟩

end Tempo.Bin
