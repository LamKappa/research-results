import MinPlus.Main
namespace MinPlus.Wire
open RealT4
abbrev Word := Bool × List Bool
abbrev Row := Word × List Bool × List Bool × List Bool

/-- Least significant magnitude digit first. Sign true means negative. -/
def value : List Bool → ℕ
  | [] => 0
  | bit::l => 2*value l + bit.toNat
def read (x : Word) : ℤ := if x.1 then -(value x.2 : ℤ) else value x.2
def write : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2 = 1) :: write w (n/2)
def put (w : ℕ) (o : Signed.Out) : Row :=
  ((decide (o.value < 0),write w o.value.natAbs),write w o.left,write w o.right,write w o.ties)
def unpack (z : Row) : Signed.Out :=
  ⟨read z.1, value z.2.1, value z.2.2.1,value z.2.2.2⟩

def width : List Word → ℕ
  | [] => 1
  | a::l => max a.2.length (width l)
def digits (a b : List Word) := max (width a) (width b)
def B (a b : List Word) := digits a b + bits (a.length+b.length)+6

theorem fits (l : List Bool) : value l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    cases b <;> simp [value,pow_succ] <;> omega

theorem read_bound (l : List Word) : Signed.width (l.map read) ≤ width l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have e : (read x).natAbs = value x.2 := by simp [read]; split <;> simp
    have hp := (Signed.width_pos _).trans_le ih
    have hh : (value x.2).log2 + 1 ≤ max x.2.length (width l) := by
      by_cases hz : value x.2 = 0
      · rw [hz]; simp; omega
      have hh := Nat.log2_self_le hz
      have lt := lt_of_le_of_lt hh (fits x.2)
      have hv : (value x.2).log2 < x.2.length := by
        by_contra! h
        exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) h)
      omega
    simp only [List.map_cons,Signed.width,width,e]
    omega

theorem write_length (w n : ℕ) : (write w n).length = w := by
  induction w generalizing n <;> simp_all [write]
theorem recover {n w : ℕ} (h : n < 2^w) : value (write w n) = n := by
  induction w generalizing n with
  | zero => simp [write,value]; simp at h; omega
  | succ w ih =>
    rw [pow_succ] at h
    rw [write,value,ih (by omega)]
    by_cases he : n%2 = 1 <;> simp [he] <;> omega

theorem unput {A D : List ℤ} {k : ℕ} {o : Signed.Out} (h : Signed.Spec A D k o) :
    unpack (put (frame A D).w o) = o := by
  let f := frame A D
  have hsize : A.length+D.length < f.N := (sizes (size A D)).1
  have hroom : 4*f.N < 2^f.w := (good A D).room
  have hl := h.1
  have hr := h.2.1
  have ht := Signed.spec_ties h
  have hv : o.value.natAbs < 2^f.w := by
    have ha : A[o.left].natAbs < 2^Signed.m A D :=
      Signed.mag_lt (Nat.le_max_left _ _) (List.getElem_mem hl)
    have hd : D[o.right].natAbs < 2^Signed.m A D :=
      Signed.mag_lt (Nat.le_max_right _ _) (List.getElem_mem hr)
    have hw : 2^Signed.m A D * 2 ≤ 2^f.w := by
      rw [← pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      change _ ≤ Signed.m A D + 2*depth (size A D) + 5
      omega
    rw [h.2.2.2.1]
    simp only [Signed.total,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem hr,Option.getD_some]
    exact (Int.natAbs_add_le _ _).trans_lt (by omega)
  have hi : o.left < 2^f.w := by omega
  have hj : o.right < 2^f.w := by omega
  have hc : o.ties < 2^f.w := by omega
  change unpack (put f.w o) = _
  have eq : (if o.value < 0 then -(o.value.natAbs : ℤ) else o.value.natAbs) = o.value := by
    split <;> omega
  simp only [unpack,put,read,decide_eq_true_eq,recover hv,recover hi,recover hj,recover hc,eq]

end MinPlus.Wire
