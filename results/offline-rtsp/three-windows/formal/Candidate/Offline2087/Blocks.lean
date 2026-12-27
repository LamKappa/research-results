import Candidate.Offline2087.GrowthBill

/-! Counting quotient edges without assuming that the intersection of
the two forests itself carries a spanning tree. Rooted block counts are
expressed as exact rationals to stay in the same algebra as the loads. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment

theorem sum_subset {A : Type} {l t : List A} {w : A → Rat} (nd : l.Nodup)
    (p : l ⊆ t) (nn : ∀ e ∈ t, 0 ≤ w e) : sumOn l w ≤ sumOn t w := by
  classical
  induction l generalizing t with
  | nil => exact nn_sum nn
  | cons e l ih =>
    have eq := List.perm_cons_erase (p (.head _))
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    have sub : l ⊆ t.erase e := by
      intro x m
      have y := eq.mem_iff.mp (p (.tail _ m))
      exact (List.mem_cons.mp y).resolve_left (fun q => h (q ▸ m))
    have a := ih k sub (fun _ m => nn _ (List.erase_subset m))
    rw [sum_perm eq]
    exact Rat.add_le_add_left.mpr a

def bit (b : Bool) : Rat := if b then 1 else 0
theorem bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> decide +kernel
theorem bit_max (b : Bool) : bit b ≤ 1 := by cases b <;> decide +kernel

variable {V : Type}
def volume (vs : List V) (S : Side V) := sumOn vs (fun v => bit (S v))
def endsIn (C : Side V) (e : Edge V) := C e.1 && C e.2
def internal (g : Graph V) (C : Side V) := sumOn g (fun e => bit (endsIn C e))

def partition (vs : List V) (blocks : List (Side V)) :=
  ∀ v ∈ vs, sumOn blocks (fun C => bit (C v))=1
def united (blocks : List (Side V)) : Side V := fun v => blocks.any (fun S => S v)
def touched (vs : List V) (D : Side V) (blocks : List (Side V)) :=
  blocks.filter (fun C => !inside vs C D)

theorem united_spec (blocks : List (Side V)) (v : V) :
    united blocks v=true ↔ ∃ C ∈ blocks, C v=true := List.any_eq_true

theorem partition_restrict {vs : List V} {cs : List (Side V)}
    (cover : partition vs cs) {xs : List (Side V)} (h : xs.Sublist cs)
    {v : V} (m : v ∈ vs) :
    sumOn xs (fun C => bit (C v)) = bit (united xs v) := by
  have le : sumOn xs (fun C => bit (C v)) ≤ 1 := by
    have b {a b : List (Side V)} (p : a.Sublist b) :
        sumOn a (fun C => bit (C v)) ≤ sumOn b (fun C => bit (C v)) := by
      induction p with
      | slnil => exact Rat.le_refl
      | cons C _ ih =>
        have n := bit_nn (C v)
        change _ ≤ bit (C v)+sumOn _ _
        grind
      | cons_cons C _ ih => exact Rat.add_le_add_left.mpr ih
    exact Rat.le_trans (b h) (by rw [cover _ m];exact Rat.le_refl)
  by_cases k : united xs v=true
  · have t := (united_spec ..).mp k
    obtain ⟨C,n,l⟩ := t
    have d := member_le (l:=xs) (fun s _ => bit_nn (s v)) n
    rw [l] at d
    rw [k];exact Rat.le_antisymm le d
  · have t (C : Side V) (n : C ∈ xs) : bit (C v)=0 := by
      have r : C v=false := by
        cases e : C v
        · rfl
        · exact False.elim (k ((united_spec ..).mpr ⟨_,n,e⟩))
      rw [r];rfl
    rw [sumOn_congr xs t,all_zero]
    exact (ite_eq_right k).symm

theorem volume_blocks {vs : List V} {cs : List (Side V)} (cover : partition vs cs)
    {xs : List (Side V)} (h : xs.Sublist cs) :
    sumOn xs (volume vs) = volume vs (united xs) := by
  unfold volume
  rw [commute]
  exact sumOn_congr vs (fun _ m => partition_restrict cover h m)

theorem endpoints_odd (C : Side V) (e : Edge V) :
    bit (crosses C e)+2*bit (endsIn C e) = bit (C e.1)+bit (C e.2) := by
  unfold crosses endsIn bit
  cases C e.1 <;> cases C e.2 <;> decide +kernel

def edgeDebit [DecidableEq V] (C : Side V) (g : Graph V) (e : Edge V) :=
  (if e ∈ g then bit (crosses C e) else 0) + 2*bit (endsIn C e)

variable [DecidableEq V] {vs : List V} {g G : Graph V} {D : Side V} {cs : List (Side V)}

omit [DecidableEq V] in
theorem covered_vertex (cover : partition vs cs) {v : V} (m : v ∈ vs) :
    ∃ C ∈ cs, C v=true := by
  have e := partition_restrict cover (List.Sublist.refl _) m
  rw [cover v m] at e
  apply (united_spec ..).mp
  unfold bit at e;split at e <;> grind

omit [DecidableEq V] in
theorem whole_vertex (cover : partition vs cs) {v : V} (m : v ∈ vs) (h : D v=false) :
    united (touched vs D cs) v=true := by
  obtain ⟨C,u,t⟩ := covered_vertex cover m
  have k : inside vs C D=false := by
    by_cases x : inside vs C D=true
    · have b := (inside_iff ..).mp x v m t
      grind
    · grind
  exact (united_spec ..).mpr ⟨C,List.mem_filter.mpr ⟨u,by simp [k]⟩,t⟩

theorem edge_debit (cover : partition vs cs) (e : Edge V) (m : Within vs e)
    (visited : ∀ e ∈ g, D e.1=false ∧ D e.2=false) :
    sumOn (touched vs D cs) (fun C => edgeDebit C g e) ≤
      2*bit (endsIn (united (touched vs D cs)) e) := by
  let xs := touched vs D cs
  have u := partition_restrict cover (show xs.Sublist cs from List.filter_sublist) m.1
  have v := partition_restrict cover (show xs.Sublist cs from List.filter_sublist) m.2
  by_cases hit : e ∈ g
  · have l := whole_vertex cover m.1 (visited e hit).1
    have r := whole_vertex cover m.2 (visited e hit).2
    change united xs e.1=true at l
    change united xs e.2=true at r
    have b (C : Side V) : edgeDebit C g e = bit (C e.1)+bit (C e.2) := by
      rw [edgeDebit,ite_eq_left hit,endpoints_odd]
    change sumOn xs _ ≤ 2*bit (endsIn (united xs) e)
    rw [sumOn_congr _ (fun C _ => b C),sumOn_add,u,v,endsIn,l,r]
    decide +kernel
  · have b (i : V) (w : i=e.1 ∨ i=e.2) :
        sumOn xs (fun C => edgeDebit C g e) ≤ 2*bit (united xs i) := by
      have a : sumOn xs (fun C => bit (C i))=bit (united xs i) := by
        rcases w with h|h
        · rw [h];exact u
        · rw [h];exact v
      rw [←a,←sum_left]
      apply sumOn_mono;intro C _
      rw [edgeDebit,ite_eq_right hit,endsIn]
      unfold bit;grind
    have l := b e.1 (.inl rfl)
    have r := b e.2 (.inr rfl)
    change sumOn xs _ ≤ 2*bit (endsIn (united xs) e)
    unfold endsIn
    cases h : united xs e.1
    · rw [h] at l;exact l
    · exact r

end Offline2087.Quota
