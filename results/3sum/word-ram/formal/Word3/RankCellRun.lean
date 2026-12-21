import Word3.RankCellAggregate

namespace Word3.Rank.CellRam
open Word3.Ram DotRam Terms
variable {A : Type} {p k n d h l s w b : ℕ} [hp : Fact p.Prime] {m : Store}

def init (p k : ℕ) : Code :=
  Raw.next (.copy 37 35) <|
  Raw.next (.const 38 (stride p k)) <|
  Raw.next (.const 39 1) <|
  Raw.next (.copy 40 36) <|
  .atom (.const 41 0)

def code (p k : ℕ) [Fact p.Prime] :=
  Code.seq (init p k) (.seq (sweep p k) (.atom (.copy 0 41)))

def ticks (p k N : ℕ) := N*rate p k+105
def stable (m u : Store) := ∀ j, (0 < j ∧ j < 37) ∨ 45 ≤ j → u j = m j

structure Room (p k b N H s w : ℕ) : Prop where
  base : 45 ≤ b
  fits : b+N*stride p k ≤ s
  words : s ≤ w
  width : stride p k ≤ w
  pos : 1 ≤ H
  term : H ≤ w
  products : H^k ≤ w
  score : N*budget p k H ≤ w

theorem run (I : Store) (r : ℕ) {H : ℕ} (l : List (Record p k)) (h : holds m b l)
    (hv : valid H l) (area : Room p k b l.length H s w) (mn : m 35 = l.length)
    (mb : m 36 = b) :
    ∃ out t, Run I r s w (code p k) m out t ∧ t ≤ ticks p k l.length ∧
      out 0 = ↑(result l) ∧ stable m out := by
  have hs := area.words
  have hb := area.base
  have hm := area.fits
  have hn := Nat.le_mul_of_pos_right l.length (stride_pos p k)
  let m₁ := set m 37 l.length
  let m₂ := set m₁ 38 (stride p k)
  let m₃ := set m₂ 39 1
  let m₄ := set m₃ 40 b
  let m₅ := set m₄ 41 0
  have r₁ : Run I r s w (.atom (.copy 37 35)) m m₁ 16 :=
    atom_value (i := .copy 37 35) (z := ↑l.length) (by simp [Instr.access];omega)
      mn (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.const 38 (stride p k))) m₁ m₂ 16 :=
    atom_value (i := .const 38 (stride p k)) (z := ↑(stride p k))
      (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast];exact area.width)
  have r₃ : Run I r s w (.atom (.const 39 1)) m₂ m₃ 16 :=
    atom_value (i := .const 39 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₄ : Run I r s w (.atom (.copy 40 36)) m₃ m₄ 16 :=
    atom_value (i := .copy 40 36) (z := ↑b) (by simp [Instr.access];omega)
      (by simp [Instr.value,m₃,m₂,m₁,Ram.set,mb]) (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.const 41 0)) m₄ m₅ 16 :=
    atom_value (i := .const 41 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have pre : Run I r s w (init p k) m m₅ 84 := .seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅)))
  have fixed : keep 37 m m₅ := fun i hi =>
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))))
  have h' : holds m₅ b l := fun i =>
    ⟨(fixed _ (by omega)).trans (h i).1,fun t => (fixed _ (by omega)).trans ((h i).2 t)⟩
  have hchoices : choices p k ≤ w := by
    apply le_trans _ area.width
    have he : 0 < choices p k := Nat.pow_pos hp.out.pos
    exact (Nat.le_mul_of_pos_right _ he).trans (Nat.le_add_left _ _)
  obtain ⟨v,time,rr,hcost,pres,hresult⟩ :=
    CellRam.sweep_run (c := 0) I r hs l h' hv hb hm
      (by simp [m₅,m₄,m₃,m₂,m₁,Ram.set]) (by simp [m₅,m₄,m₃,m₂,Ram.set])
      (by simp [m₅,m₄,m₃,Ram.set]) (by simp [m₅,m₄,Ram.set]) (by simp [m₅]) hchoices
      area.pos area.term area.products (by simpa using area.score) (by omega)
  rw [Nat.zero_add] at hresult
  have hres : result l ≤ l.length*budget p k H := by
    unfold result
    apply le_trans (List.sum_le_length_nsmul _ (budget p k H) ?_)
    · simp
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact histogram_le _ _ (hv x hx)
  have last : Run I r s w (.atom (.copy 0 41)) v (set v 0 (result l)) 16 :=
    atom_value (i := .copy 0 41) (z := ↑(result l)) (by simp [Instr.access];omega) hresult
      (by rw [Int.natAbs_natCast];exact hres.trans area.score)
  exact ⟨_,_,.seq pre (.seq rr last),by unfold ticks;omega,set_same _ _ _,fun j hj =>
    (set_ne _ _ (by omega)).trans ((pres _ (by omega)).trans (fixed _ (by omega)))⟩

theorem score_run [DecidableEq A] (I : Store) (r : ℕ) (D : Data A p d)
    (hn : D.Sizes n) (P : Plan p d h l) (hk : 0 < k) (targets : List A)
    (hall : targets.toFinset = D.target) (hu : targets.Nodup)
    (table : holds m b (records D P k targets))
    (area : Room p k b (d.choose (k+k)*(targets.length*p^h)) (n^2+1) s w)
    (mn : m 35 = ↑(d.choose (k+k)*(targets.length*p^h))) (mb : m 36 = b) :
    ∃ out t, Run I r s w (code p k) m out t ∧
      t ≤ ticks p k (d.choose (k+k)*(targets.length*p^h)) ∧
      out 0 = ↑(D.cert P k) ∧ stable m out := by
  rw [← length_records D P k] at area mn ⊢
  obtain ⟨u,t,rr,ht,he,hf⟩ := CellRam.run I r _ table (counts_valid D hn P targets k) area mn mb
  rw [result_eq_cert D P targets hall hu hk] at he
  exact ⟨_,_,rr,ht,he,hf⟩

end Word3.Rank.CellRam
