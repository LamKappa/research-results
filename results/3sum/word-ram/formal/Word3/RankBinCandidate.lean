import Word3.RankBinSide

/-! A candidate row on one side: indirect representative gathering,
compressed reindexing, histogram construction and the full B statistic. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Partition Finset
variable {A : Type} [DecidableEq A] {p d h l h' l' k t j s w base c : ℕ} [Fact p.Prime]
variable {P : Plan p d h l} {Q : Plan p d h' l'} {x : A → Dig p d} {row : Row p d}
variable {S : Shared} {R : Side A} {m u : Store}

structure Conditions (S : Shared) (R : Side A) (P : Plan p d h l) (x : A → Dig p d)
    (base t k s w : ℕ) : Prop where
  descriptor : Shape S R.loc p t s
  header : t+2 < 35
  keys : Codes R.items.toFinset (P.full ∘ x) R.key R.items.length
  pos : ∀ i ∈ R.items, R.pos i < S.stride
  dim : 0 < d
  prime : p ≤ w
  dimWord : d ≤ w
  word : s ≤ w
  width : width p k ≤ w
  square : R.loc.len^2 ≤ w
  nth : (R.loc.len+1)^k ≤ w
  ordinals : d^k ≤ w
  space : finishAt S R p k ≤ s
  digits : 60+k ≤ base
  labels : 60+k ≤ R.loc.tags
  positions : 60+k ≤ R.loc.positions
  matrix : 60+k ≤ S.base
  digitEnd : ∀ i ∈ R.items, base+R.pos i*d+d ≤ S.tmp

structure ResidentInput (m : Store) (S : Shared) (R : Side A) (x : A → Dig p d)
    (row : Row p d) (base t j : ℕ) : Prop where
  resident : Resident m S t R
  dim : m 45 = d
  digitPtr : m 49 = base
  digits : ∀ i ∈ R.items, Block m (base+R.pos i*d) (x i)
  entry : ∀ i ∈ R.items, m (rowBase S j + R.pos i) = ↑(row (x i)).val

theorem Conditions.lo (H : Conditions S R P x base t k s w) :
    60+k ≤ S.tmp :=
  H.positions.trans ((Nat.le_add_right _ _).trans H.descriptor.posEnd)

theorem Conditions.fit (H : Conditions S R P x base t k s w) {labels : A → ℕ}
    (codes : Codes R.items.toFinset (Q.full ∘ x) labels R.items.length) :
    (layout S R p base x labels).Fits k s w := by
  have hlo : S.tmp ≤ resultAt S R p := by unfold resultAt outBase;omega
  have hout : resultAt S R p + R.items.length = top S R p := by rw [R.length];rfl
  have htmp : S.tmp ≤ top S R p := by rw [← hout];omega
  have he : (layout S R p base x labels).count = R.loc.len := R.length
  refine ⟨H.dim,H.dimWord,H.word,H.width,?_,?_,?_,H.digits,H.positions,H.lo.trans hlo,?_,?_,?_,?_⟩
  · rw [he];exact H.square
  · rw [he];exact H.nth
  · rw [Layout.stop, Layout.table,he]
    exact H.space
  · rw [he]
    exact H.descriptor.posEnd.trans htmp
  · exact hout.le
  · exact fun i hi => (H.digitEnd i hi).trans htmp
  · exact fun i hi => codes.bound i (List.mem_toFinset.mpr hi)

theorem side_run (I : Store) (r : ℕ) (H : Conditions S R P x base t k s w)
    (ready : ResidentInput m S R x row base t j) (hk : 0 < k)
    (href : P.Refines Q row) (hbase : rowBase S j + S.stride ≤ S.tmp)
    (hj : m 6 = j) (hc : m 41 = c) (hlim : c + d^k*limit p k R.loc.len ≤ w) :
    ∃ out time, Run I r s w (side p k t) m out time ∧ time ≤ sideTime p k d R.loc.len ∧
      out 41 = ↑(c+bScore R.items.toFinset x (Q.full ∘ x) k) ∧
      ProtectedSide S k (finishAt S R p k) m out := by
  have ht := H.lo
  have hspace := H.space
  have hs := H.descriptor.temp
  have hhi : top S R p + R.loc.len ≤ s := by unfold finishAt endAt outBase at hspace;omega
  have hlo : S.tmp ≤ resultAt S R p := by unfold resultAt outBase;omega
  have hor : resultAt S R p + R.loc.len = top S R p := rfl
  let m₀ := set m 0 0
  have r₀ : Run I r s w (.atom (.const 0 0)) m m₀ 16 :=
    atom_value (i := .const 0 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have fm₀ (i) (hi : 5 ≤ i) : m₀ i = m i := set_ne _ _ (by omega)
  have mem := ready.resident.move H.descriptor
    (show Ranges m m₀ S S.tmp from fun i hi _ => fm₀ _ (by omega))
  have rawA (i) (hi : i ∈ R.items) : m₀ (rowBase S j+R.pos i) = ↑(row (x i)).val := by
    have hm := H.matrix
    exact (fm₀ _ (by unfold rowBase;omega)).trans (ready.entry i hi)
  obtain ⟨v,labels,rv,_,codes,dataV,control,frame⟩ :=
    Partition.side_run I r H.word H.prime H.descriptor mem
      ((fm₀ _ (by decide)).trans hj) (acc := 0) (set_same _ _ _)
      (by simpa using H.square) hbase H.pos href H.keys rawA
  have moved := mem.move H.descriptor frame
  obtain ⟨u,ru,cfg,keep⟩ := configure_run I r H.word H.prime H.header H.descriptor
    (by omega) hhi moved.placed
  have low (i) (hi : 22 ≤ i)
      (hj : i<35 ∨ i=41 ∨ i=45 ∨ i=49 ∨ 60 ≤ i) (ho : i < S.tmp ∨ top S R p ≤ i) :
      u i = m i := (keep i hj).trans ((frame i hi ho).trans (fm₀ _ (by omega)))
  let L := layout S R p base x labels
  have hn : L.count = R.loc.len := R.length
  have hfit : L.Fits k s w := H.fit codes
  have hready : L.Ready u := by
    have tab : L.table = top S R p + R.loc.len := by rw [Layout.table,hn];rfl
    refine ⟨by rw [tab];exact cfg.table,by rw [hn];exact cfg.count,
      (low _ (by decide) (by decide) (by omega)).trans ready.dim,cfg.one,
      (low _ (by decide) (by decide) (by omega)).trans ready.digitPtr,cfg.positions,
      cfg.ids,cfg.types,cfg.prime,?_,?_,?_⟩
    · have hp' := hfit.pos
      exact data_move moved.positions (fun i hi _ => keep _ (by omega))
    · have := hfit.tags
      exact data_move dataV (fun i hi _ => keep _ (by omega))
    intro a ha l
    have hstop := H.digitEnd a ha
    have := H.digits
    exact (low (base + R.pos a*d + l.val) (by omega) (by omega) (by omega)).trans (ready.digits a ha l)
  have h₄₁ := (low 41 (by decide) (by decide) (by omega)).trans hc
  obtain ⟨out,uCost,rr,hcost,he,hsteady⟩ := Layout.run I r hready hfit h₄₁ hk H.ordinals
    (by rw [hn];exact hlim) codes
  have full := Run.seq r₀ (Run.seq rv (Run.seq ru rr))
  refine ⟨_,_,full,?_,he,?_⟩
  · rw [hn] at hcost
    unfold sideTime
    omega
  intro i hi
  have stop : L.stop k = finishAt S R p k := by rw [Layout.stop,Layout.table,hn];rfl
  have hsafe : L.Safe k i := by
    have tmp : L.typesAt = top S R p := rfl
    unfold Layout.Safe
    rw [stop,tmp]
    omega
  apply (hsteady _ hsafe).trans
  rcases hi with h|h
  · exact (keep _ (by omega)).trans ((control _ h.1 h.2).trans (fm₀ _ h.1))
  · have htop : top S R p ≤ finishAt S R p k := by unfold finishAt endAt outBase;omega
    exact low _ (by omega) (by omega) (by omega)

end Word3.Rank.BinData
