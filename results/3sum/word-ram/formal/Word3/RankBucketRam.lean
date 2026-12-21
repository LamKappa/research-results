import Word3.RankBinCandidate

/-! The full three-side B test, including the recomputation of temporary
class IDs and the scan controller's program interface. The width bound is
uniform in the numerical label values. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Partition Finset ScanRam
variable {A : Type} [DecidableEq A] {p d h l h' l' k t j s w base K n : ℕ} [Fact p.Prime]
variable {P : Plan p d h l} {Q : Plan p d h' l'} {x : A → Dig p d} {row : Row p d}
variable {D : Data A p d} {S : Shared} {L R C : Side A} {m u v I : Store}

def cap (p k d n : ℕ) := initialB n d k + d^k*limit p k n

def tripleEnd (S : Shared) (L R C : Side A) (p k : ℕ) :=
  max (finishAt S L p k) (max (finishAt S R p k) (finishAt S C p k))

structure Prepared (D : Data A p d) (P : Plan p d h l) (S : Shared)
    (L R C : Side A) (base k K s w n : ℕ) : Prop where
  sizes : D.Sizes n
  setA : L.items.toFinset = D.left
  setB : R.items.toFinset = D.right
  setC : C.items.toFinset = D.target
  Aok : Conditions S L P D.x base 25 k s w
  Bok : Conditions S R P D.y base 28 k s w
  Cok : Conditions S C P D.z base 31 k s w
  endRows : S.base+FieldRam.height p d K*S.stride ≤ S.tmp
  width : cap p k d n ≤ w

structure Ready (m : Store) (D : Data A p d) (S : Shared) (L R C : Side A)
    (row : Row p d) (base j : ℕ) : Prop where
  a : ResidentInput m S L D.x row base 25 j
  b : ResidentInput m S R D.y row base 28 j
  c : ResidentInput m S C D.z row base 31 j

def bucketCodeAll (p k : ℕ) [Fact p.Prime] : Code :=
  Raw.next (.const 41 0) <|
    .seq (side p k 25) <|
      .seq (side p k 28) <|
        .seq (side p k 31) (.atom (.copy 0 41))

def tripleTime (p k d A B C : ℕ) :=
  sideTime p k d A + sideTime p k d B + sideTime p k d C + 36

def evalB (L R C : Side A) (p k d : ℕ) [Fact p.Prime] : Evaluation where
  code := bucketCodeAll p k
  price _ := tripleTime p k d L.loc.len R.loc.len C.loc.len

theorem limit_mono {N : ℕ} (p k : ℕ) (h : N ≤ n) : limit p k N ≤ limit p k n :=
  Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _))

theorem ProtectedSide.chain {i j : ℕ} (a : ProtectedSide S k i m u)
    (b : ProtectedSide S k j u v) : ProtectedSide S k (max i j) m v := by
  intro t ht
  exact (b _ (by omega)).trans (a _ (by omega))

theorem ResidentInput.move {upper : ℕ} (ready : ResidentInput m S R x row base t j)
    (cond : Conditions S R P x base t k s w) (frame : ProtectedSide S k upper m u)
    (hrow : rowBase S j + S.stride ≤ S.tmp) : ResidentInput u S R x row base t j := by
  have hhead := cond.header
  have ht := cond.descriptor.header
  have hd := cond.digits
  have hs := cond.positions
  have hk := cond.labels
  have ha := cond.descriptor.tagsEnd
  have hb := cond.descriptor.posEnd
  have hn := R.length
  have hm : 60+k ≤ rowBase S j := cond.matrix.trans (Nat.le_add_right _ _)
  have low (i) (h₁ : 22 ≤ i) (h₂ : i < 35) : u i = m i := frame i (by omega)
  have high (i) (h₁ : 60+k ≤ i) (h₂ : i < S.tmp) : u i = m i := frame i (by omega)
  obtain ⟨⟨H,labels,positions⟩,dim,ptr,vals,proj⟩ := ready
  have placed : Placed u S R.loc t :=
    ⟨(low _ (by decide) (by decide)).trans H.base,(low _ (by decide) (by decide)).trans H.stride,
      (low _ (by decide) (by decide)).trans H.tmp,(low _ (by omega) (by omega)).trans H.tags,
      (low _ (by omega) (by omega)).trans H.positions,(low _ (by omega) (by omega)).trans H.len⟩
  refine ⟨⟨placed,data_move labels (fun _ hi hj => high _ (by omega) (by omega)),
    data_move positions (fun _ hi hj => high _ (by omega) (by omega))⟩,
    (frame _ (by omega)).trans dim,(frame _ (by omega)).trans ptr,?_,?_⟩
  · intro i hi t
    have := cond.digitEnd i hi
    exact (high _ (by omega) (by omega)).trans (vals i hi t)
  intro i hi
  have := cond.pos i hi
  exact (high _ (by omega) (by omega)).trans (proj i hi)

theorem Prepared.lengths (H : Prepared D P S L R C base k K s w n) :
    L.loc.len ≤ n ∧ R.loc.len ≤ n ∧ C.loc.len ≤ n := by
  obtain ⟨ha,hb,hc⟩ := H.sizes
  rw [← H.setA,List.toFinset_card_of_nodup L.unique,L.length] at ha
  rw [← H.setB,List.toFinset_card_of_nodup R.unique,R.length] at hb
  rw [← H.setC,List.toFinset_card_of_nodup C.unique,C.length] at hc
  exact ⟨ha,hb,hc⟩

theorem run_three (I : Store) (r : ℕ) (H : Prepared D P S L R C base k K s w n)
    (hk : 0 < k) (hj : j < FieldRam.height p d K)
    (input : Ready m D S L R C row base j) (h6 : m 6 = j) (href : P.Refines Q row) :
    ∃ out time, Run I r s w (bucketCodeAll p k) m out time ∧
      time ≤ tripleTime p k d L.loc.len R.loc.len C.loc.len ∧
      out 0 = ↑(D.bucket Q k) ∧ ProtectedSide S k (tripleEnd S L R C p k) m out := by
  have hstart := H.Aok.lo
  have hs := H.Aok.descriptor.temp
  have hw := H.Aok.word
  have hrow : rowBase S j + S.stride ≤ S.tmp := by
    have he := Nat.mul_le_mul_right S.stride hj
    rw [Nat.succ_mul] at he
    exact (show rowBase S j + S.stride ≤ S.base+FieldRam.height p d K*S.stride by
      unfold rowBase;omega).trans H.endRows
  have hscore : D.bucket Q k ≤ initialB n d k := D.bucket_bound Q H.sizes k
  have hlim := H.width
  unfold cap at hlim
  have hl := H.lengths
  have bounds (u N : ℕ) (h : u ≤ D.bucket Q k) (hl : N ≤ n) :
      u+d^k*limit p k N ≤ w :=
    (Nat.add_le_add (h.trans hscore) (Nat.mul_le_mul_left _ (limit_mono _ _ hl))).trans hlim
  let z := set m 41 0
  have r₀ : Run I r s w (.atom (.const 41 0)) m z 16 :=
    atom_value (i := .const 41 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have f₀ : ProtectedSide S k S.tmp m z := fun i hi => set_ne _ _ (by omega)
  have iA := input.a.move H.Aok f₀ hrow
  obtain ⟨u,ta,ra,ha,sa,fa⟩ := side_run (c := 0) I r H.Aok iA hk href hrow
    ((set_ne _ _ (by decide)).trans h6) (by simp [z]) (bounds 0 _ (Nat.zero_le _) hl.1)
  rw [Nat.zero_add,H.setA] at sa
  have iB := (input.b.move H.Bok f₀ hrow).move H.Bok fa hrow
  have u6 : u 6 = j := (fa _ (Or.inl (by decide))).trans ((set_ne _ _ (by decide)).trans h6)
  obtain ⟨v,tb,rb,hb,sb,fb⟩ := side_run I r H.Bok iB hk href hrow u6 sa
    (bounds _ _ (by unfold Data.bucket;omega) hl.2.1)
  rw [H.setB] at sb
  have iC := (input.c.move H.Cok f₀ hrow).move H.Cok (fa.chain fb) hrow
  have v6 := (fb 6 (Or.inl (by decide))).trans u6
  obtain ⟨y,tc,rc,hc,sc,fc⟩ := side_run I r H.Cok iC hk href hrow v6 sb
    (bounds _ _ (by unfold Data.bucket;omega) hl.2.2)
  rw [H.setC] at sc
  change y 41 = ↑(D.bucket Q k) at sc
  have hcap : D.bucket Q k ≤ w := hscore.trans (by omega)
  have r₄ : Run I r s w (.atom (.copy 0 41)) y (set y 0 (D.bucket Q k)) 16 :=
    atom_value (i := .copy 0 41) (z := ↑(D.bucket Q k)) (by simp [Instr.access];omega)
      sc (by rw [Int.natAbs_natCast];omega)
  have frames := fa.chain (fb.chain fc)
  refine ⟨_,_,.seq r₀ (.seq ra (.seq rb (.seq rc r₄))),?_,set_same _ _ _,?_⟩
  · unfold tripleTime
    omega
  intro i hi
  unfold tripleEnd at hi
  exact (set_ne _ _ (by omega)).trans ((frames _ hi).trans (set_ne _ _ (by omega)))

end Word3.Rank.BinData
