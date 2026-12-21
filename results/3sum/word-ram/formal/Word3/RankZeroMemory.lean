import Word3.RankPositions

namespace Word3.Rank.Deploy
open Word3.Ram
variable {a b n s w lo hi : ℕ} {m u : Store}

def erase (lo hi : ℕ) : Code :=
  Raw.next (.copy 0 lo) <| Raw.next (.bin 1 .sub hi lo) blank

theorem erase_run (I : Store) (r : ℕ) (hs : s ≤ w) (hb : 22 ≤ b) (hn : b+n ≤ s)
    (hl : 2 ≤ lo) (hl' : lo < s) (hh : 2 ≤ hi) (hh' : hi < s)
    (h₁ : m lo = b) (h₂ : m hi = ↑(b+n)) :
    ∃ out, Run I r s w (erase lo hi) m out (n*54+71) ∧
      (∀ i < n, out (b+i) = 0) ∧ outside m out b n := by
  let x := set m 0 b
  let y := set x 1 n
  have r₁ : Run I r s w (.atom (.copy 0 lo)) m x 16 :=
    DotRam.atom_value (i := .copy 0 lo) (z := ↑b) (by simp [Instr.access];omega)
      h₁ (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 1 .sub hi lo)) x y 16 :=
    DotRam.atom_value (i := .bin 1 .sub hi lo) (z := ↑n) (by simp [Instr.access];omega)
      (by rw [Instr.value,show x hi = ↑(b+n) from (set_ne _ _ (by omega)).trans h₂,
          show x lo = b from (set_ne _ _ (by omega)).trans h₁,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  obtain ⟨out,run,he,hf⟩ := blank_run (m := y) I r hs hb hn
    ((set_ne _ _ (by decide)).trans (set_same _ _ _)) (set_same _ _ _)
  have all := Run.seq r₁ (Run.seq r₂ run)
  rw [show n*54+71 = 16+(16+(n*54+37)+1)+1 by omega]
  exact ⟨out,all,he,fun i h g => (hf _ h g).trans ((set_ne _ _ (by omega)).trans
    (set_ne _ _ (by omega)))⟩

def initializeArrays (k : ℕ) : Code :=
  .seq (convert (copyA k)) <|
  .seq (convert (copyB k)) <|
  .seq (convert (copyC k)) <|
  .seq (erase 25 26) (erase (header k+23) (header k+13))

namespace Job
variable {p k : ℕ} [hp : Fact p.Prime] {J : Job p k}

theorem writes_ids (reg : J.Regions s w) (hf : outside m u a n)
    (hl : J.ids ≤ a) : J.preserve m u := by
  intro i hi
  have ho := preserved_above reg hi
  exact hf _ (by omega) (by omega)

theorem writes_labels (reg : J.Regions s w) (hf : outside m u a n)
    (hl : J.O ≤ a) (hhi : a+n ≤ J.M) : J.preserve m u := by
  intro i hi
  have ord := reg.order
  have lo := preserved_above reg hi
  unfold retainedSlot inputSlot at hi
  exact hf _ (by omega) (by omega)

theorem offsets_move (reg : J.Regions s w) (valid : J.Valid)
    (h : J.Offsets m) (f : ∀ i, J.positions ≤ i → i < J.tmp → u i = m i) :
    J.Offsets u := by
  have ha := (primaries_length J.x.A).trans valid.admissible.lengthA
  have hb := (primaries_length J.x.B).trans valid.admissible.lengthB
  have hc := (primaries_length J.x.C).trans valid.admissible.lengthC
  have ht := reg.posEnd
  constructor
  · apply Partition.data_move h.left
    intro i hi hj
    simp only [Collision.unique,List.length_map] at hj
    exact f _ hi (by omega)
  · apply Partition.data_move h.right
    intro i hi hj
    simp only [Collision.unique,List.length_map] at hj
    exact f _ (by omega) (by omega)
  · apply Partition.data_move h.target
    intro i hi hj
    simp only [Collision.unique,List.length_map] at hj
    exact f _ (by omega) (by omega)

theorem blank_arrays (I : Store) (r : ℕ) (h : J.Cache m) (valid : J.Valid)
    (reg : J.Regions s w) :
    ∃ out t, Run I r s w (initializeArrays k) m out t ∧ t ≤ 1250*J.n+518 ∧
      J.Cache out ∧ J.Offsets out ∧
      (∀ i < 3*J.n, out (J.ids+i) = 0) ∧ (∀ i < 4*J.total, out (J.O+i) = 0) ∧
      J.preserve m out ∧ ∀ i, J.tmp ≤ i → out i = m i := by
  have ord := reg.order
  have ha := valid.admissible.lengthA
  have hb := valid.admissible.lengthB
  have hc := valid.admissible.lengthC
  have he := reg.idEnd
  have hf := reg.posEnd
  have hm := reg.full
  have htotal := reg.rawLength
  obtain ⟨v,ta,ra,hta,hA,fa⟩ := convert_A I r h valid reg
  have sa := writes_ids reg fa (by omega)
  have hv := h.move valid reg sa
  obtain ⟨z,tb,rb,htb,hB,fb⟩ := convert_B I r hv valid reg
  have sb := writes_ids reg fb (by omega)
  have hz := hv.move valid reg sb
  obtain ⟨y,tc,rc,htc,hC,fc⟩ := convert_C I r hz valid reg
  have sc := writes_ids reg fc (by omega)
  have hy := hz.move valid reg sc
  have offsetY : J.Offsets y := by
    refine ⟨Partition.data_move hA ?_,Partition.data_move hB ?_,hC⟩
    · intro i hi hj
      have := primaries_length J.x.A
      simp only [Collision.unique,List.length_map] at hj
      exact (fc _ (by omega) (by omega)).trans (fb _ (by omega) (by omega))
    intro i hi hj
    have := primaries_length J.x.B
    simp only [Collision.unique,List.length_map] at hj
    exact fc _ (by omega) (by omega)
  obtain ⟨v₁,r₁,h₁,g₁⟩ := erase_run (n := 3*J.n) (lo := 25) (hi := 26) I r reg.short
    (by omega : 22 ≤ J.ids) (by omega) (by decide) (by omega) (by decide) (by omega)
    hy.directory.aID (by rw [he];exact hy.directory.aPos)
  have p₁ := writes_ids reg g₁ le_rfl
  have hv₁ := hy.move valid reg p₁
  obtain ⟨v₂,r₂,h₂,g₂⟩ := erase_run (n := 4*J.total) (lo := header k+23) (hi := header k+13)
    I r reg.short (by omega : 22 ≤ J.O) (by omega) (by omega) (by omega) (by omega) (by omega)
    hv₁.saved.base (by rw [hm];exact hv₁.inputs.1.matrixBase)
  have p₂ := writes_labels reg g₂ le_rfl hm.le
  have hv₂ := hv₁.move valid reg p₂
  have all := Run.seq ra (Run.seq rb (Run.seq rc (Run.seq r₁ r₂)))
  refine ⟨v₂,_,all,by omega,hv₂,offsets_move reg valid offsetY ?_,?_,h₂,
    (((sa.trans sb).trans sc).trans p₁).trans p₂,?_⟩
  · intro i hi _
    exact (g₂ _ (by omega) (by omega)).trans (g₁ _ (by omega) (by omega))
  · intro i hi
    exact (g₂ _ (by omega) (by omega)).trans (h₁ i hi)
  intro i hi
  exact (g₂ _ (by omega) (by omega)).trans ((g₁ _ (by omega) (by omega)).trans
    ((fc _ (by omega) (by omega)).trans ((fb _ (by omega) (by omega)).trans
      (fa _ (by omega) (by omega)))))

end Job
end Word3.Rank.Deploy
