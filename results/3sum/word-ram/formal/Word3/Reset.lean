import Word3.Access
namespace Word3.Trie
open Ram

def clear : Nat → Code
  | 0 => tmp.assign 1 (num 1)
  | i+1 => .seq (clear i) (tmp.store (.op .add (.reg 0) (num i)) (num 0))
def setup := clear 6

variable {D : Device} {B x i : Nat} {m n : Store}

theorem clear_ok (hB : m 0 = (B:Int)) (ok : enough D B 1) (hi : i ≤ 6) :
    tmp.Ends D (clear i) m (33+101*i) fun v =>
      v 0 = B ∧ v 1 = 1 ∧ (∀ j < i, v (B+j) = 0) ∧
      (∀ j ≥ 2, j < B ∨ B+i ≤ j → v j = m j) := by
  obtain ⟨lo,le,hw⟩ := ok
  unfold past edge at le
  induction i with
  | zero =>
    have lit : Good D m (num 1) 1 := ⟨by simp [num,Term.Ready];omega,rfl⟩
    apply (lit.move (by omega : 1 < D.words) (by simp [tmp,Temp.span,num,Term.height];omega)).ends
    exact ⟨(set_ne _ _ (by decide : 0 ≠ 1)).trans hB, set_same ..,
      fun j hj => (Nat.not_lt_zero _ hj).elim, fun _ _ _ => set_ne _ _ (by omega)⟩
  | succ k ih =>
    obtain ⟨n,r,a,b,q,f⟩ := ih (by omega)
    have ptr : Good D n (.op .add (.reg 0) (num k)) (B+k) := by
      simp [Good, Term.Ready, Term.val,Term.External,a,num,Op.eval]
      omega
    have v : Good D n (num 0) 0 := ⟨Nat.zero_le _,rfl⟩
    have u := ptr.put v (by omega) (by simp [tmp,Temp.span,num,Term.height];omega)
    apply ((r.seq u).le (by simp [num,Term.charge];omega)).ends
    refine ⟨(set_ne _ _ (by omega : 0 ≠ B+k)).trans a,
      (set_ne _ _ (by omega : 1 ≠ B+k)).trans b,?_,?_⟩
    · intro j hj
      by_cases e : j=k
      · subst j;exact set_same ..
      · exact (set_ne _ _ (by omega)).trans (q j (by omega))
    · intro j hj hq
      exact (set_ne _ _ (by omega)).trans (f j hj (by omega))

theorem setup_ok (hB : m 0 = (B:Int)) (ok : enough D B 1) :
    tmp.Ends D setup m 639 fun n =>
      n 0 = B ∧ n 1 = 1 ∧ Holds B init n ∧ (∀ q, content B init n q = 0) ∧
      ∀ j ≥ 2, j < B ∨ B+6 ≤ j → n j = m j := by
  apply (clear_ok hB ok (Nat.le_refl 6)).imp
  rintro v ⟨a,b,c,f⟩
  have hz (u i : Nat) (hu : u ≤ 1) (hi : i < 3) : v (edge B u i) = 0 := by
    unfold edge
    rw [Nat.add_assoc]
    exact c _ (by omega)
  refine ⟨a,b,⟨fun i hi => hz 0 i (by decide) hi,?_⟩,
    fun q => hz _ _ (init.bound q) (by decide), f⟩
  intro p hp i hi
  rw [hz _ i (init.bound p) (by omega)]
  have ne : 2*p+i ≠ 1 := by omega
  simp [init,ne]

end Word3.Trie
