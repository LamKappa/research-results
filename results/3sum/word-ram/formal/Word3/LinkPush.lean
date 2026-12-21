import Word3.LinkState

/-! Store one list node. The sentinel of length zero handles an empty
bucket, with no assumption of zero-initialized scratch storage. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def addr (a : Term) := Term.op .add (.reg 17) (.op .mul (num 2) a)
def current := addr (.op .add (.reg 6) (num 1))
def nextSlot := Term.op .add current (num 1)
def oldLen := Term.mem (addr (.reg 5))
def succLen := Term.op .add oldLen (num 1)
def push := Code.seq (tmp.store current succLen) (tmp.store nextSlot (.reg 5))

def writeNode (m : Store) (C i j n : ℕ) :=
  Ram.set (Ram.set m (row C (i+1)) ((n+1:ℕ):ℤ)) (row C (i+1)+1) j

theorem writeNode.outside {z r : ℕ} (m : Store)
    (h : r < row C (i+1) ∨ row C (i+1)+1 < r) : writeNode m C i j z r = m r := by
  rw [writeNode,set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem addr_good (h : Slots D C N) (hc : m 17 = C) (hi : i ≤ N)
    (r : ℕ) (hr : r < 8) (he : m r = i) : Good D m (addr (.reg r)) (row C i) := by
  obtain ⟨h0,h1,h2⟩ := h
  simp [Good,addr,num,Term.Ready,Term.val,Term.External,Op.eval,row,hc,he]
  omega

theorem current_good (h : Slots D C N) (hc : m 17 = C) (hi : i < N)
    (he : m 6 = i) : Good D m current (row C (i+1)) := by
  obtain ⟨h0,h1,h2⟩ := h
  simp [Good,current,addr,num,Term.Ready,Term.val,Term.External,Op.eval,row,hc,he]
  omega

theorem next_good (h : Slots D C N) (hc : m 17 = C) (hi : i < N)
    (he : m 6 = i) : Good D m nextSlot (row C (i+1)+1) := by
  obtain ⟨h0,h1,h2⟩ := h
  simp [Good,nextSlot,current,addr,num,Term.Ready,Term.val,Term.External,Op.eval,row,hc,he]
  omega

theorem push_run (h : Slots D C N) (hc : m 17 = C) (hi : i < N) (hx : m 6 = i)
    (hj : j ≤ N) (hy : m 5 = j) (hz : z < N) (hs : m (row C j) = z) :
    tmp.Realizes D push m (writeNode m C i j z) 512 := by
  have hn := h.bound
  have hb := h.start
  obtain ⟨h1,h2⟩ := h.loc (i:=i+1) hi
  obtain ⟨h3,h4⟩ := h.loc hj
  have ha := current_good h hc hi hx
  have ht : Good D m oldLen z :=
    (addr_good h hc hj 5 (by decide) hy).load (by omega) (by omega) (by omega) hs
  have hl : Good D m succLen (z+1) := by
    refine ⟨⟨ht.1,show Int.natAbs 1 ≤ D.limit by omega,?_⟩,?_⟩
    · rw [ht.2]
      simp [num,Term.val,Op.eval]
      omega
    · simp only [succLen,Term.val,Op.eval,num,ht.2]
      omega
  have r1 := ha.put hl (by omega)
    (by simp [tmp,Temp.span,Term.height,current,addr,num,succLen,oldLen];omega)
  let m' := Ram.set m (row C (i+1)) ((z+1:ℕ):ℤ)
  have hu : m' 17 = C := (set_ne _ _ (by omega : 17 ≠ row C (i+1))).trans hc
  have hr : m' 6 = i := (set_ne _ _ (by omega : 6 ≠ row C (i+1))).trans hx
  have ht' : Good D m' (.reg 5) j := by
    have h5 : m' 5 = j := (set_ne _ _ (by omega : 5 ≠ row C (i+1))).trans hy
    simp [Good,Term.Ready,Term.val,Term.External,h5]
    omega
  have r2 := (next_good h hu hi hr).put ht' h2
    (by simp [tmp,Temp.span,Term.height,nextSlot,current,addr,num];omega)
  exact (r1.seq r2).le (by simp [Term.charge,current,addr,num,succLen,oldLen,nextSlot])

end Word3.Probe.Link
