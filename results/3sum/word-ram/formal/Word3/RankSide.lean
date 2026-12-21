import Word3.RankGatherSetup

namespace Word3.Rank.Partition
open Word3.Ram
variable {A : Type} {s w t j acc p d h l h' l' : ℕ} {m u : Store} {S : Shared} {D : Descriptor}

structure Side (A : Type) where
  loc : Descriptor
  items : List A
  key : A → ℕ
  pos : A → ℕ
  length : items.length = loc.len
  unique : items.Nodup

structure Resident (m : Store) (S : Shared) (t : ℕ) (R : Side A) : Prop where
  placed : Placed m S R.loc t
  keys : data m R.loc.tags R.items R.key
  positions : data m R.loc.positions R.items R.pos

def top (S : Shared) (R : Side A) (p : ℕ) := endAt (S.tmp+R.loc.len) p R.loc.len
def resultAt (S : Shared) (R : Side A) (p : ℕ) := outBase (S.tmp+R.loc.len) p R.loc.len

variable {R : Side A}

theorem Resident.move {q : ℕ} (h : Resident m S t R) (layout : Shape S R.loc p t s)
    (stable : Ranges m u S q) : Resident u S t R := by
  have hl := R.length
  have h₁ := layout.tags
  have h₂ := layout.positions
  have h₃ := layout.tagsEnd
  have h₄ := layout.posEnd
  exact ⟨h.placed.move layout stable,data_move h.keys (fun j hi hj => stable _ (by omega)
    (Or.inl (by omega))),data_move h.positions (fun j hi hj => stable _ (by omega)
    (Or.inl (by omega)))⟩

theorem arrange_run (I : Store) (r : ℕ) (hs : s ≤ w) (layout : Shape S R.loc p t s)
    (mem : Resident m S t R) (hj : m 6 = j) (ha : m 0 = acc)
    (hbase : rowBase S j + S.stride ≤ S.tmp) (hpos : ∀ i ∈ R.items, R.pos i < S.stride)
    {y : A → ℕ} (hy : ∀ i ∈ R.items, y i ≤ w)
    (hdata : ∀ i ∈ R.items, m (rowBase S j+R.pos i) = ↑(y i)) :
    ∃ out, Run I r s w (arrange t) m out (122*R.loc.len+173) ∧
      Input out (S.tmp+R.loc.len) R.loc.tags S.tmp R.loc.len acc ∧
      data out R.loc.tags R.items R.key ∧ data out S.tmp R.items y ∧
      preserve m out ∧ Ranges m out S (S.tmp+R.loc.len) := by
  have hl := R.length
  have hT := layout.temp
  have hB := layout.words
  have ha' := layout.positions
  have htop := layout.posEnd
  have hmat := layout.matrix
  have hrow : 22 ≤ rowBase S j := hmat.trans (Nat.le_add_right _ _)
  obtain ⟨v,r₁,hv,hscore,hkeep,hv'⟩ := load_params I r hs layout mem.placed hj (by omega)
  have hmem := mem.move layout (show Ranges m v S S.tmp from fun i hi _ => hv' i hi)
  rw [← hl] at hv
  have hres (i) (hi : i ∈ R.items) : v (rowBase S j + R.pos i) = ↑(y i) :=
    (hv' _ (by omega)).trans (hdata i hi)
  obtain ⟨g,r₂,hg,values,guard⟩ := gather_run I r hs ha' (by omega) (by omega)
    hmem.positions hres hy (fun _ _ => by omega) (fun i hi => by have := hpos i hi;omega) hv
  have same : Ranges m g S (S.tmp+R.loc.len) :=
    fun i hi hh => (guard _ (by omega) (by omega)).trans (hv' i hi)
  have reg0 : g 0 = acc := (guard _ (by decide) (by omega)).trans (hscore.trans ha)
  have reg3 : g 3 = ↑(S.tmp+R.loc.len) := by rw [← hl];exact hg.dest
  obtain ⟨out,r₃,init,pr,kept⟩ := set_params I r hs layout (mem.move layout same).placed reg0 reg3
  have final : Ranges m out S (S.tmp+R.loc.len) :=
    fun i hi he => (kept i hi).trans (same i hi he)
  refine ⟨out,?_,init,(mem.move layout final).keys,?_,?_,final⟩
  · rw [show 122*R.loc.len+173 = 101+(R.items.length*122+3+67+1)+1 by omega]
    have all := Run.seq r₁ (.seq r₂ r₃)
    exact all
  · exact data_move values fun i hi _ => kept _ (by omega)
  · exact (hkeep.trans (fun i hi hu => guard i (by omega) (by omega))).trans pr

variable [DecidableEq A] [Fact p.Prime]

theorem side_run (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w)
    (layout : Shape S R.loc p t s) (mem : Resident m S t R)
    (hj : m 6 = j) (ha : m 0 = acc) (hc : acc + R.loc.len^2 ≤ w)
    (hbase : rowBase S j + S.stride ≤ S.tmp) (hpos : ∀ i ∈ R.items, R.pos i < S.stride)
    {x : A → Dig p d} {P : Plan p d h l} {Q : Plan p d h' l'} {row : Row p d}
    (href : P.Refines Q row)
    (hk : Codes R.items.toFinset (P.full ∘ x) R.key R.items.length)
    (hdata : ∀ i ∈ R.items, m (rowBase S j+R.pos i) = ↑(row (x i)).val) :
    ∃ out labels, Run I r s w (sideCode p t) m out (sideTicks p R.loc.len) ∧
      out 0 = ↑(acc + aScore R.items.toFinset (Q.full ∘ x)) ∧
      Codes R.items.toFinset (Q.full ∘ x) labels R.items.length ∧
      data out (resultAt S R p) R.items labels ∧
      preserve m out ∧ Ranges m out S (top S R p) := by
  obtain ⟨v,rr,init,keys,rows,pr,same⟩ := arrange_run I r hs layout mem hj ha hbase hpos
    (y := fun i => (row (x i)).val) (fun _ _ => (ZMod.val_lt _).le.trans hp) hdata
  have hl := R.length
  have ht := layout.tagsEnd
  have htmp := layout.words
  have hsize := layout.capacity
  rw [← hl] at init hc hsize
  obtain ⟨out,labels,run,hscore,hlabels,_,values,keep,hf⟩ :=
    candidate I r hs hp layout.tags (by omega) (by omega) le_rfl (by omega)
      hsize hc R.unique href hk keys rows init
  have htop : S.tmp+R.loc.len ≤ top S R p := by unfold top endAt outBase;omega
  refine ⟨out,labels,?_,hscore,hlabels,?_,pr.trans keep,?_⟩
  · have h := Run.seq rr run
    rw [hl] at h
    rw [sideTicks,show price p R.loc.len + 122*R.loc.len + 174 = 122*R.loc.len + 173 + price p R.loc.len + 1 by omega]
    exact h
  · unfold resultAt
    rw [← hl]
    exact values
  intro i hi hout
  have h': i < S.tmp + R.items.length ∨ endAt (S.tmp+R.items.length) p R.items.length ≤ i := by
    rw [hl]
    exact hout.imp_left fun h => by omega
  exact (hf i hi h').trans (same _ hi (by omega))

end Word3.Rank.Partition
