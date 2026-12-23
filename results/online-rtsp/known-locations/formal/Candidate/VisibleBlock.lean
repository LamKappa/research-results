import Candidate.StableRank
import Candidate.Batches
namespace OnlineRTSP.Bit
open Stack Batch
variable {I J : Type} {n : I → Nat} {s : I → Expr}
    {α : Type} {A : I → Type} [ca : ∀ i, Codec (A i)]
    {l : ∀ i, List (A i)} {w : ∀ i,A i → Rat}

abbrev Bin (α : Type) := Bool × List α × List α

def members (b : Bin α) := b.2.1++b.2.2

def pairBin (a b : Bin α) : Bin α := (false,members a,members b)

def displayBin : Block α → Bin α
  | .blank => (false,[],[])
  | .single x => (true,[x],[])
  | .join a b => (false,ids a,ids b)

theorem members_all (x : Block α) : members (displayBin x)=ids x := by
  cases x <;> rfl

theorem paired_view (a b : Block α) :
    displayBin (.join a b)=pairBin (displayBin a) (displayBin b) := by
  rw [pairBin,members_all,members_all];rfl

def binSum (f : α→Rat) (b : Bin α) := sumOn (members b) f

theorem sum_bin (f : α→Rat) (a : Block α) : binSum f (displayBin a)=Batch.mass f a := by
  rw [binSum,members_all];rfl

theorem sorted_image (f : α→Rat) (l : List (Block α)) :
    (sortB f l).map displayBin=rankList (binSum f) (l.map displayBin) := by
  apply List.map_mergeSort
  intro a _ b _;rw [sum_bin,sum_bin]

def compress (f : α→Rat) (l : List (Bin α)) : List (Bin α) :=
  match rankList (binSum f) l with
  | a::b::xs => pairBin a b::xs
  | q => q

def blankBin (α : Type) : Bin α := (false,[],[])

theorem compress_eq (f : α→Rat) (l : List (Bin α)) :
    let v := rankList (binSum f) l
    compress f l=if v.tail.isEmpty then v else
      pairBin (v.headD (blankBin α)) (v.tail.headD (blankBin α)) :: v.tail.tail := by
  unfold compress;cases rankList (binSum f) l with
  | nil => rfl
  | cons x v => cases v <;> rfl

theorem compress_bound [Codec α] (f : α→Rat) (l : List (Bin α)) :
    width (compress f l)≤width l := by
  have t : width (rankList (binSum f) l)=width l := same_width (List.mergeSort_perm ..)
  rw [←t];unfold compress
  cases rankList (binSum f) l with
  | nil => exact Nat.le_refl _
  | cons a v =>
    cases v with
    | nil => exact Nat.le_refl _
    | cons b tl =>
      have := width_append a.2.1 a.2.2
      have := width_append b.2.1 b.2.2
      have e : width a=width a.1+(width a.2.1+width a.2.2+1)+1 := by
        obtain ⟨x,y,z⟩ := a;rw [width_pair,width_pair]
      have g : width b=width b.1+(width b.2.1+width b.2.2+1)+1 := by
        obtain ⟨x,y,z⟩ := b;rw [width_pair,width_pair]
      simp only [width_cons,pairBin,width_pair,members]
      have := width_bool false
      omega

theorem loop_width [Codec α] (f : α→Rat) (l : List (Bin α)) (k : Nat) :
    width (repeatN (compress f) l k) ≤ width l := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (compress_bound _ _) ih

end OnlineRTSP.Bit

