import Candidate.Offline2087.Accounting
import Candidate.BitShadow
import Candidate.Offline2087.Fund
namespace Offline2087.Distribution
open OnlineRTSP OnlineRTSP.Network

variable {A : Type} {l L : Table A} {D : Nat}
theorem total_nn (n : positive l) : 0 ≤ total l :=
  nn_sum (fun v m => Rat.le_of_lt (n v m))
theorem element (n : positive l) {v : A × Rat} (m : v ∈ l) : v.2 ≤ total l :=
  Payment.member_le (fun a h => Rat.le_of_lt (n a h)) m
theorem mass_le (l : Table A) (n : positive l) (p : A → Bool) : mass l p ≤ total l := by
  apply sumOn_mono;intro v m;have := n _ m;split <;> grind
theorem earlier {l L : Table A} (h : l.Sublist L) (a : positive L) :
    positive l ∧ total l ≤ total L := by
  refine ⟨fun _ m => a _ (h.subset m),?_⟩
  induction h with
  | slnil => exact Rat.le_refl
  | @cons l L x _ ih =>
    have k := a x (.head _)
    have p := ih (fun _ m => a _ (.tail _ m))
    change total l ≤ x.2+total L
    grind
  | cons_cons _ _ ih => exact Rat.add_le_add_left.mpr (ih (fun _ m => a _ (.tail _ m)))

theorem fill_empty {t : Rat} (h : t≤0) (p : A → Bool) (f : A → A) (l : Table A) :
    fill p f t l=l := by
  cases l with
  | nil => rfl
  | cons a l => rcases a with ⟨a,w⟩;rw [fill,ite_eq_left h]

theorem fill_append (p : A → Bool) (f : A → A) (t : Rat) (l r : Table A)
    (n : positive l) :
    fill p f t (l++r)=fill p f t l++fill p f (t-mass l p) r := by
  induction l generalizing t with
  | nil =>
    change fill p f t r=[]++fill p f (t-0) r
    rw [show t-0=t by grind,List.nil_append]
  | cons a l ih =>
    rcases a with ⟨a,w⟩
    have k : positive l := fun _ h => n _ (.tail _ h)
    have g := mass_nn k p
    have y : 0<w := n _ (.head _)
    change _ = _++fill p f (t-((if p a then w else 0)+mass l p)) r
    rw [List.cons_append,fill,fill]
    split
    · rw [fill_empty (show t-((if p a then w else 0)+mass l p) ≤ 0 by split <;> grind)];rfl
    · split
      · split
        · rw [List.cons_append,ih _ k,show t-(w+mass l p)=t-w-mass l p by grind]
        · rw [fill_empty (show t-(w+mass l p) ≤ 0 by grind),List.cons_append,List.cons_append]
      · rw [List.cons_append,ih _ k,show t-(0+mass l p)=t-mass l p by grind]

theorem tickSize (d : 0<D) {t : Rat} (f : IntegralAt D t) (a : 0≤t) (b : t≤1) :
    Bit.width t ≤ 8*(1+2*digits D)+7 := by
  have h := f.size d a b
  rw [width_one] at h
  have := (Bit.rwidth t).2;omega

variable [Bit.Codec A]
def tableCap (w n b : Nat) := (w+(8*(1+2*b)+7)+1+1)*n+1

theorem rows_limit {M N : Nat} (d : 0<D) (n : positive l) (one : total l ≤ 1)
    (f : fine D l) (u : ∀ a ∈ l, Bit.width a.1 ≤ M) (k : l.length ≤ N) :
    Bit.width l ≤ tableCap M N (digits D) := by
  have v (x) (m : x ∈ l) : Bit.width x ≤ M+(8*(1+2*digits D)+7)+1 := by
    have t := tickSize d (f _ m) (Rat.le_of_lt (n _ m)) (Rat.le_trans (element n m) one)
    change Bit.width (x.1,x.2) ≤ _
    rw [Bit.width_pair]
    exact Nat.add_le_add (Nat.add_le_add (u x m) t) (Nat.le_refl _)
  exact Nat.le_trans (Bit.width_list v)
    (Nat.add_le_add (Nat.mul_le_mul_left _ k) (Nat.le_refl _))

def fillCap (w n b t : Nat) :=
  (8*(t+(1+2*b)+1)+7)+tableCap w (n+1) b+1

def run (p : A → Bool) (f : A → A) (t : Rat) (l : Table A) := (t-mass l p,fill p f t l)
def mapped (l : Table A) (f : A → A) := l.map (fun t => f t.1)

theorem fill_size (p : A → Bool) (f : A → A) (t : Rat) (d : 0<D)
    (z : IntegralAt D t) (n : normalized L) (a : fine D L) (prior : l.Sublist L) :
    Bit.width (run p f t l) ≤
      fillCap (Bit.width L+Bit.width (mapped L f)) L.length (digits D) (width t) := by
  obtain ⟨q,c⟩ := earlier prior n.1
  have small : total l ≤ 1 := by rw [←n.2];exact c
  have u : fine D l := fun _ m => a _ (prior.subset m)
  have cap : ∀ x ∈ fill p f t l, Bit.width x.1 ≤ Bit.width L+Bit.width (mapped L f) := by
    intro x m
    obtain ⟨y,k,h⟩ := rows p f t l x m
    have ok := prior.subset k
    rcases h with eq|⟨_,eq⟩
    · rw [eq]
      have e := Bit.width_mem ok
      change Bit.width (y.1,y.2) ≤ _ at e
      rw [Bit.width_pair] at e;omega
    · rw [eq]
      exact Nat.le_trans (Bit.width_mem (show f y.1 ∈ mapped L f from
        List.mem_map.mpr ⟨_,ok,rfl⟩)) (Nat.le_add_left ..)
  have tab := rows_limit d (positive_fill p f t l q) (by rw [total_fill];exact small)
    (fine_fill p f t l u z) cap (Nat.le_trans (length_fill ..) (Nat.add_le_add prior.length_le
      (Nat.le_refl 1)))
  have left := (mass_fine u p).size d (mass_nn q p) (Rat.le_trans (mass_le _ q p) small)
  rw [width_one] at left
  have r := width_sub t (mass l p)
  have e := (Bit.rwidth (t-mass l p)).2
  rw [run,Bit.width_pair,fillCap];omega

end Offline2087.Distribution
