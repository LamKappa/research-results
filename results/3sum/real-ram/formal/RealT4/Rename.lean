import RealT4.RowParams
import RealT4.TagMachine

namespace RealT4.AP
open RealT4.Machine

def label (r i : ℕ) := Sphere.code (slack r) (Sphere.height r) i
def named (r : ℕ) (ids : List ℕ) (i : ℕ) := label r (ids.idxOf i)
def plusTag (r : ℕ) (ids : List ℕ) (i : ℕ) :=
  if i ∈ ids then named r ids i + 1 else 0

variable {M h r : ℕ} {ids : List ℕ}

theorem label_small (hr : 0 < r) (i : ℕ) : label r i < Sphere.extra r :=
  (Sphere.small_code (slack_pos r) _ _).trans_le (Sphere.width_bound hr)

theorem named_inj (hids : ids.length ≤ r) {i j : ℕ} (hi : i ∈ ids) (hj : j ∈ ids)
    (he : named r ids i = named r ids j) : i=j := by
  have ha := List.idxOf_lt_length_iff.mpr hi
  have hb := List.idxOf_lt_length_iff.mpr hj
  have ht := Sphere.row_injective r
    (a₁:=⟨_,ha.trans_le hids⟩) (a₂:=⟨_,hb.trans_le hids⟩) he
  have hidx : ids.idxOf i=ids.idxOf j := congrArg Fin.val ht
  have hp : (⟨ids.idxOf i,ha⟩:Fin ids.length) = ⟨ids.idxOf j,hb⟩ := Fin.ext hidx
  exact (List.idxOf_get ha).symm.trans ((congrArg ids.get hp).trans (List.idxOf_get hb))

theorem named_mid (hids : ids.length ≤ r) {i j l : ℕ} (hi : i ∈ ids) (hj : j ∈ ids)
    (hl : l ∈ ids) (he : named r ids i + named r ids j = 2*named r ids l) :
    named r ids i = named r ids l ∧ named r ids j = named r ids l := by
  have hidx : ∀ t ∈ ids, ids.idxOf t < r := fun t ht =>
    (List.idxOf_lt_length_iff.mpr ht).trans_le hids
  have hv := Sphere.row_free r ⟨_,hidx _ hi⟩ ⟨_,hidx _ hj⟩ ⟨_,hidx _ hl⟩ he
  exact ⟨congrArg (Sphere.row r) hv.1,congrArg (Sphere.row r) hv.2⟩

def assign (h r : ℕ) (ids : List ℕ) (j : ℕ) (t : MapN) : MapN :=
  match ids with
  | [] => t
  | i::is => assign h r is (j+1) (Machine.Tree.write h i (label r j+1) t)
def directory (h r : ℕ) (ids : List ℕ) := assign h r ids 0 .empty

theorem assign_spec (c : Spec M h) (r : ℕ) (ids : List ℕ)
    (hn : ids.Nodup) (hk : ∀ i ∈ ids, i ≤ M) (j : ℕ) (t : MapN) {a : ℕ} (ha : a ≤ M) :
    Machine.Tree.fetch h a (assign h r ids j t) 0 =
      if a ∈ ids then label r (j+ids.idxOf a)+1 else Machine.Tree.fetch h a t 0 := by
  induction ids generalizing j t with
  | nil => simp [assign]
  | cons i ids ih =>
    obtain ⟨hf,hn⟩ := List.nodup_cons.mp hn
    have hi := (hk i (by simp)).trans_lt c.full
    rw [assign, ih hn (fun k h => hk k (by simp [h])),Machine.Tree.fetch_write
      (ha.trans_lt c.full) hi]
    by_cases he : i=a
    · subst i; simp [hf]
    · rw [List.idxOf_cons_ne ids he]
      by_cases hj : a ∈ ids <;> simp [Ne.symm he,hj,show j+1+ids.idxOf a=j+(ids.idxOf a+1) by omega]

theorem directory_spec (c : Spec M h) (r : ℕ) (hn : ids.Nodup) (hk : ∀ i ∈ ids, i ≤ M)
    {a : ℕ} (ha : a ≤ M) :
    Machine.Tree.fetch h a (directory h r ids) 0 = plusTag r ids a := by
  rw [directory, assign_spec c _ _ hn hk _ _ ha]
  simp [plusTag,named]

abbrev DirContext := ℕ × Sphere.Radix
abbrev DirStep := DirContext × ℕ × IndexState ℕ

def putNameP : Code DirStep (IndexState ℕ) :=
  let d : Gate DirStep DirContext := L
  let old := (state : Gate DirStep (IndexState ℕ))
  .bind (.seq (.gate (.pair d.snd old.fst)) Sphere.encodeP)
    (.bind (.seq (.gate (.pair (.pair (.fst (.fst L))
      (.pair (.fst (.snd L)) (.snd (.snd (.snd L))))) (.nat .add R (.lit 1))))
      Machine.Tree.writeP)
      (.gate (.pair (.nat .add (.fst (.snd (.snd (.fst L)))) (.lit 1)) R)))

def directoryP : Code (DirContext × List ℕ) MapN :=
  .seq (.seq (.gate (.pair L (.pair R (.pair (.lit 0) .empty))))
     (.scan putNameP)) (.gate R)

theorem directory_scan (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) (hw : Sphere.extra r ≤ M)
    (ids : List ℕ) (hk : ∀ i ∈ ids, i ≤ M) (j : ℕ) (t : MapN) (hj : j+ids.length ≤ r) :
    Runs M (.scan putNameP) ((h,slack r,Sphere.height r),ids,j,t) (j+ids.length,assign h r ids j t)
      (1+ids.length*(170+h*290)) := by
  have hd := ((Sphere.height_le r).trans ((Sphere.root_le_bits r).trans
      (Sphere.SpecHeight c hr hm)))
  have ha := (Sphere.width_bound hr).trans hw
  induction ids generalizing j t with
  | nil => exact .scanNil (by simp)
  | cons i ids ih =>
    have hi := hk i (by simp)
    have hc := (label_small hr j).trans_le hw
    rw [List.length_cons] at hj
    rw [assign,List.length_cons,show j+(ids.length+1)=j+1+ids.length by omega]
    let w := Machine.Tree.write h i (label r j+1) t
    refine Runs.scanCons (z:=(j+1,w)) (b:=165+h*290) ?_
      (ih (fun k he => hk k (by simp [he])) (j+1) w (by omega)) ?_
    · apply Runs.bind (y:=label r j) (a:=55+h*130) (b:=105+h*160)
      · apply Runs.seq (y:=((slack r,Sphere.height r),j)) (a:=16)
          (b:=35+Sphere.height r*130)
        · exact .gate rfl (by simp [Gate.safe]) (by decide)
        · exact Sphere.encode_runs (slack_pos r) c.two (hd.trans c.depth) (by omega) ha
        · omega
      · apply Runs.bind (y:=w) (a:=82+h*160) (b:=18)
        · apply Runs.seq (y:=((h,i,t),label r j+1)) (a:=31) (b:=50+h*160)
          · refine .gate rfl ?_ (by decide)
            simp only [Gate.safe,Gate.val,Arith.act,true_and]
            exact ⟨by omega,hc⟩
          · exact Machine.Tree.writeP_runs _ _ c.two c.depth hi
          · omega
        · refine .gate rfl ?_ (by decide)
          simp only [Gate.safe,Gate.val,Arith.act,true_and,and_true]
          exact ⟨by omega,show j+1 ≤ M by omega⟩
        · omega
      · omega
    · rw [Nat.succ_mul]; omega

theorem directory_runs (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) (hw : Sphere.extra r ≤ M)
    (hk : ∀ i ∈ ids, i ≤ M) (hl : ids.length ≤ r) :
    Runs M directoryP ((h,slack r,Sphere.height r),ids) (directory h r ids)
      (20+ids.length*(170+h*290)) := by
  have hs := directory_scan c hr hm hw ids hk 0 .empty (by simpa)
  apply Runs.seq (y:=(0+ids.length,directory h r ids)) (a:=16+ids.length*(170+h*290)) (b:=2)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 14)) hs (by omega)
  · exact .gate rfl (by simp [Gate.safe]) (by decide)
  · omega

end RealT4.AP
