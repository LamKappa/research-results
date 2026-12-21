import Word3.Reset

/-! A stream of key/value records is supplied in ordinary contiguous
memory. None of the keys is used as a physical address. -/
namespace Word3.Trie.Batch
open Ram

def ptr := Term.op .add (.reg 7) (.op .mul (num 2) (.reg 6))
def valPtr := Term.op .add ptr (num 1)
def load := Code.seq (tmp.assign 2 (.mem ptr))
    (.seq (tmp.assign 5 (.mem valPtr)) (tmp.assign 3 (.reg 16)))

def Installed (m : Store) (src N : Nat) (code : Nat → Nat) (val : Nat → Int) :=
  ∀ i < N, m (src+2*i) = (code i:Int) ∧ m (src+2*i+1) = val i

structure Room (D : Device) (s B d N : Nat) : Prop where
  starts : 17 ≤ s
  separate : s + 2*N ≤ B
  space : enough D B (1+N*d)
  short : d ≤ D.limit

structure Data (D : Device) (d N : Nat) (code : Nat → Nat) (val : Nat → Int) : Prop where
  keys : ∀ i < N, code i < 2^d
  codes : ∀ i < N, code i ≤ D.limit
  values : ∀ i < N, (val i).natAbs ≤ D.limit

structure Args (B d s i : Nat) (t : Directory) (m : Store) : Prop where
  base : m 0 = B
  last : m 1 = t.top
  index : m 6 = i
  first : m 7 = s
  depth : m 16 = d

variable {D : Device} {B d x N i s : Nat} {code : Nat → Nat} {val : Nat → Int}
  {m n : Store} {t u : Directory}

theorem Args.transfer (h : Args B d s i t m)
    (e : ∀ j, j ≤ 1 ∨ 6 ≤ j → n j = m j) : Args B d s i t n :=
  ⟨(e _ (by decide)).trans h.base, (e _ (by decide)).trans h.last,
    (e _ (by decide)).trans h.index, (e _ (by decide)).trans h.first,
    (e _ (by decide)).trans h.depth⟩

theorem Room.high (r : Room D s B d N) : B ≤ D.words ∧ 17 ≤ B ∧ D.words ≤ D.limit := by
  have ha := r.starts
  have hb := r.separate
  obtain ⟨_,h,k⟩ := r.space
  unfold past edge at h
  exact ⟨by omega,by omega,k⟩

theorem addr_good (r : Room D s B d N) (hi : i < N) (h : Args B d s i t m) :
    Good D m ptr (s+2*i) ∧ Good D m valPtr (s+2*i+1) := by
  have ha := r.starts
  have hb := r.separate
  obtain ⟨hc,hd,he⟩ := r.high
  simp [Good,valPtr,ptr,num,Term.Ready,Term.val,Term.External,Op.eval,h.first,h.index]
  omega

theorem load_one (r : Room D s B d N) (a : Data D d N code val)
    (init : Installed m s N code val) (hi : i < N) (h : Args B d s i t m) :
    tmp.Ends D load m 522 fun n => n 2 = code i ∧ n 3 = d ∧ n 5 = val i ∧
      Args B d s i t n ∧ ∀ j, j ≤ 1 ∨ 6 ≤ j → n j = m j := by
  have ha := r.starts
  have hb := r.separate
  obtain ⟨hc,hd,he⟩ := r.high
  obtain ⟨hk,hv⟩ := init i hi
  have hr := ((addr_good r hi h).1.load (by omega) (by omega) (a.codes i hi) hk).move
    (by omega : 2 < D.words) (by simp [tmp,Term.height,Temp.span,ptr,num];omega)
  let x := Ram.set m 2 (code i:Int)
  have hx : Args B d s i t x := h.transfer (fun _ _ => set_ne _ _ (by omega))
  have heq : x (s+2*i+1) = val i := (set_ne _ _ (by omega)).trans hv
  have q := (addr_good r hi hx).2
  have ready : (.mem valPtr : Term).Ready D x 8 16 := by
    rw [Term.Ready,q.2,Int.toNat_natCast,heq]
    exact ⟨q.1,⟨by omega,by omega⟩,.inr (by omega),a.values i hi⟩
  have u := tmp.assign_ok ready (by simp [tmp,Term.height,Temp.span,ptr,valPtr,num];omega)
    (by omega : 5 < D.words)
  rw [Term.val,q.2,Int.toNat_natCast,heq] at u
  let y := Ram.set x 5 (val i)
  have he' : y 16 = d := (set_ne _ _ (by decide : 16 ≠ 5)).trans hx.depth
  have dg : Good D y (.reg 16) d := by
    exact ⟨⟨by omega,.inr (Nat.le_refl _),by rw [he',Int.natAbs_natCast];exact r.short⟩,he'⟩
  have v := dg.move (by omega : 3 < D.words) (by simp [tmp,Temp.span,Term.height];omega)
  have keep (j : Nat) (hj : j ≤ 1 ∨ 6 ≤ j) : Ram.set y 3 d j = m j := by
    simp [y,x,Ram.set,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 5 by omega]
  apply ((hr.seq (u.seq v)).le (by decide : _ ≤ 522)).ends
  exact ⟨by simp [Ram.set,y,x],set_same ..,by simp [Ram.set,y],h.transfer keep,keep⟩

end Word3.Trie.Batch
