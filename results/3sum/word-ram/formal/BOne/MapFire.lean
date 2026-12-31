import BOne.MapInput

/-! Execute the key/weight builder in a relocated band. The entries
and all internal sums are bounded before invoking the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

def Contents (d : X → ℕ) {N : X → ℕ} (k : (x : X) → Fin (N x) → ℕ)
    (v : (x : X) → Fin (N x) → ℤ) (x : X) (_ y : Store) :=
  Present (head (N x)) (d x) (1+N x*d x) (total (k x) (v x)) y

theorem Input.invoke (a : Input C d k v) (hb : NatFast C B) (g : Fill.Free C B (room N d)) :
    Does (holding C B (tape d k v)) N
      (Stays (holding C B (tape d k v)) B (room N d) (Contents d k v)) := by
  obtain ⟨r,hr⟩ := Resolve.local_word a.weights a.count
  have large : Bound C.n (fun x => C.n x+2) := ⟨1,by simp⟩
  obtain ⟨w,hw⟩ := (a.depth.read.word.add (a.depth.short.pow 2)).add
    ((a.count.word.add (Bound.const _ 1)).mul (large.pow r))
  obtain ⟨c,hc⟩ := (Tiny.const C.n 1928).add ((Tiny.const C.n 1989).mul a.depth.short.tiny)
  refine framed_call (word:=w) (clock:=c) (c:=Trie.Batch.build true)
    ((forget C B (tape d k v)).nat hb) (fun h => g.place h.1) ?_
  intro x D m h cap small _
  let R : Device := ⟨D.input,D.length,room N d x,D.limit⟩
  obtain ⟨lo,hi⟩ := g.place h.1
  have lim : room N d x ≤ D.limit := (Nat.le_add_left ..).trans (hi.trans small)
  have budget : d x + 2^d x + (N x+1)*(C.n x+2)^r ≤ D.limit := (hw x).trans cap
  have tick : Trie.Batch.price (N x) (d x) ≤ charge (C.n x) (N x) c := by
    apply le_trans _ (Nat.mul_le_mul_left (N x+1) (hc x))
    change 677+(1251+1989*d x)*N x ≤ (N x+1)*(1928+1989*d x)
    rw [Nat.succ_mul (N x),Nat.mul_comm (N x),Nat.add_comm 677]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have ready : Trie.Batch.Room R 17 (head (N x)) (d x) (N x) :=
    ⟨le_rfl,le_rfl,⟨by unfold head;omega,le_rfl,lim⟩,(Nat.le_add_right (d x) _).trans ((Nat.le_add_right ..).trans budget)⟩
  have key (i : ℕ) (h : i < N x) : pad (k x) i < 2^d x := by
    rw [pad,dite_eq_left h];exact a.short _ _
  have wt (i : ℕ) (h : i < N x) : (pad (v x) i).natAbs ≤ (C.n x+2)^r := by
    rw [pad,dite_eq_left h];exact hr _ _
  have top : (N x+1)*(C.n x+2)^r ≤ D.limit := (Nat.le_add_left ..).trans budget
  have one : (C.n x+2)^r ≤ D.limit := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans top
  have data : Trie.Batch.Data R (d x) (N x) (pad (k x)) (pad (v x)) :=
    ⟨key,fun i l => (key i l).le.trans ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans budget)),
      fun i l => (wt i l).trans one⟩
  obtain ⟨b,e,f,j,t⟩ := exposed (k:=k x) (v:=v x) (d:=d x) h.2.2.2
  obtain ⟨z,steps,u,y,i,done⟩ := Trie.Batch.sums ready data wt
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans top) t b e f j
  refine ⟨z,steps,u,y.trans tick,i,done.size,done.valid,?_⟩
  exact fun m a => (done.data m a).trans (congrFun (sum_eq _ _) m)

end BOne.Dict
