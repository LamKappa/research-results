import RealT4.PhysicalAP
import Diagonal
namespace MinPlus
open RealT4 RealT4.AP

def grid {α : Type} (n m : ℕ) (f : ℕ → ℕ → α) :=
  (List.range n).flatMap fun i => (List.range m).map (f i)

@[simp] theorem grid_len {α} (n m : ℕ) (f : ℕ → ℕ → α) :
    (grid n m f).length = n*m := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    unfold grid at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.succ_mul]

theorem grid_mem {α} {n m : ℕ} {f : ℕ → ℕ → α} {x : α} (hx : x ∈ grid n m f) :
    ∃ i < n, ∃ j < m, f i j = x := by
  simpa [grid] using hx

theorem grid_total {α} (n m : ℕ) (f : ℕ → ℕ → α) (z : α → ℤ) :
    total (grid n m f) z =
    total (List.range n) (fun i => total (List.range m) (fun j => z (f i j))) := by
  unfold grid
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,total_cons]
    unfold total at *
    rw [List.map_append,List.sum_append,ih,List.map_map]; rfl

structure Frame where
  d : ℕ
  w : ℕ
  X : ℕ → ℕ
  Y : ℕ → ℕ

namespace Frame
variable (f : Frame)
def b := 2^f.d
def N := f.b*f.b
def H := 2^f.w
def R := 4*f.H
def u := (f.w+2)*3
def a (g i : ℕ) := g*f.b+i
def j (k g i : ℕ) := k+f.N-f.a g i
def U (g : ℕ) (i : ℕ) := f.X (f.a g i)
def V (k g : ℕ) (i : ℕ) := f.Y (f.j k g i)
def localVal (k g i : ℕ) := f.U g i + f.V k g i

structure Good : Prop where
  room : 4*f.N < f.H
  xl : ∀ a, f.X a < f.H
  yl : ∀ j, f.Y j < f.H

theorem bp : 0 < f.b := by unfold b; positivity
theorem np : 0 < f.N := Nat.mul_pos f.bp f.bp
theorem bn : f.b ≤ f.N := Nat.le_mul_of_pos_right _ f.bp
theorem big : f.R ^ 3 = lim f.u := by
  unfold R H lim u
  rw [pow_mul,pow_add]; ring
theorem al {g i : ℕ} (hg : g < f.b) (hi : i < f.b) : f.a g i < f.N := by
  have h := Nat.mul_le_mul_right f.b hg
  rw [Nat.succ_mul] at h
  unfold a N; omega
theorem jl {k : ℕ} (hk : k < f.N) (g i : ℕ) : f.j k g i < 2*f.N := by unfold j; omega

def dig (s z : ℕ) := if s = 0 then 0 else z / 2^(s-1) % 2
theorem dig_lt (s z : ℕ) : dig s z < 2 := by unfold dig; split <;> omega

def L (s h l i : ℕ) : Left :=
  let g := l / f.b
  let p := l % f.b
  let z := f.U g i
  ((l*2+dig s z)*f.R+i/2^h,
   (i+f.b-p)*f.R+(f.H+z/2^s-f.X l/2^s),0,1)
def D (s q r : ℕ) : Right :=
  let z := f.Y (q+f.b-r)
  (r*f.R+(f.H+f.Y q/2^s-z/2^s),q*2+dig s z,1)
def query (k g p x y c : ℕ) : Ask :=
  ((f.a g p*2+x)*f.R+c, f.j k g p*2+y)
def lefts (s h : ℕ) := grid f.N f.b (f.L s h)
def rights (s : ℕ) := grid (2*f.N) (2*f.b) (f.D s)

theorem div_a {i : ℕ} (hi : i < f.b) (g : ℕ) : f.a g i / f.b = g := by
  rw [a,Nat.mul_comm, Nat.mul_add_div f.bp,Nat.div_eq_of_lt hi,Nat.add_zero]
theorem mod_a {i : ℕ} (hi : i < f.b) (g : ℕ) : f.a g i % f.b = i := by
  rw [a,Nat.mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

variable {f} (hf : f.Good)
include hf
theorem roomR : 4*f.N < f.R := by have := hf.room; unfold R; omega

theorem row_eq {g p x c i : ℕ} (hp : p < f.b) (hx : x < 2) (hc : c < f.R)
    (hi : i < f.b) (s h k y l : ℕ) :
    (f.L s h l i).1 = (f.query k g p x y c).1 ↔
      l = f.a g p ∧ dig s (f.U g i) = x ∧ i/2^h = c := by
  have ir : i / 2^h < f.R := (Nat.div_le_self _ _).trans_lt
    (hi.trans_le (f.bn.trans (by have := roomR hf; omega)))
  simp only [L,query,radix ir hc,radix (dig_lt _ _) hx]
  constructor
  · rintro ⟨⟨el,h₁⟩,h₂⟩
    subst l
    rw [f.div_a hp] at h₁; exact ⟨rfl,h₁,h₂⟩
  · rintro ⟨el,h₁,h₂⟩
    subst l
    rw [f.div_a hp]; exact ⟨⟨rfl,h₁⟩,h₂⟩

omit hf in
theorem shift {g p i : ℕ} (hg : g < f.b) (hp : p < f.b) (hi : i < f.b) (k : ℕ) :
    f.j k g p+f.b-(i+f.b-p) = f.j k g i := by
  have ha := f.al hg hp; have hb := f.al hg hi
  unfold j a; unfold a at ha hb; omega

omit hf in
theorem delta {z x : ℕ} (h : x < z) (y : ℕ) : z+x-y < 4*z := by omega

omit hf in
theorem cancel {z x y v w : ℕ} (h : x < z) (e : w < z) :
    z+y-x = z+v-w ↔ y+w=x+v := by omega

theorem key_eq {g p i : ℕ} (hg : g < f.b) (hp : p < f.b) (hi : i < f.b) (s h k r : ℕ) :
    (f.L s h (f.a g p) i).2.1 = (f.D s (f.j k g p) r).1 ↔
      i+f.b-p = r ∧ Diag.score (f.U g) (f.V k g) s i =
        Diag.score (f.U g) (f.V k g) s p := by
  have e₁ := (Nat.div_le_self _ (2^s)).trans_lt (hf.xl (f.a g i))
  have e₂ := (Nat.div_le_self _ (2^s)).trans_lt (hf.xl (f.a g p))
  have e₃ := (Nat.div_le_self _ (2^s)).trans_lt (hf.yl (f.j k g p))
  have e₅ := (Nat.div_le_self _ (2^s)).trans_lt (hf.yl (f.j k g i))
  simp only [L,D,f.div_a hp,f.mod_a hp,U]
  rw [R,radix (delta e₁ _) (delta e₃ _)]
  apply and_congr_right
  intro hr
  subst r
  rw [shift hg hp hi k]; unfold Diag.score U V; exact cancel e₂ e₅

theorem raw {k g p x y c : ℕ} (hk : k < f.N) (hg : g < f.b) (hp : p < f.b)
    (hx : x < 2) (hy : y < 2) (hc : c < f.R) (s h : ℕ) :
    rawAnswer (f.lefts s h) (f.rights s) (f.query k g p x y c) 0 =
    total (List.range f.b) (fun i =>
      if Diag.score (f.U g) (f.V k g) s i = Diag.score (f.U g) (f.V k g) s p ∧
          dig s (f.U g i) = x ∧ dig s (f.V k g i) = y ∧ i/2^h = c then (1:ℤ) else 0) := by
  unfold rawAnswer answer lefts rights
  rw [grid_total, total_unique List.nodup_range (List.mem_range.mpr (f.al hg hp))]
  · apply total_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [grid_total,total_unique List.nodup_range (List.mem_range.mpr (f.jl hk g p))]
    · have hr : i+f.b-p < 2*f.b := by omega
      rw [total_unique List.nodup_range (List.mem_range.mpr hr)]
      · have he : (f.D s (f.j k g p) (i+f.b-p)).2.1 = (f.query k g p x y c).2 ↔
            dig s (f.V k g i) = y := by
          simp only [D,query,shift hg hp hi' k,radix (dig_lt _ _) hy,true_and,V]
        simp only [wt,row_eq hf hp hx hc hi',key_eq hf hg hp hi',true_and, he]
        simp only [L,D,one_mul,and_true]
        split_ifs <;> first | rfl | tauto
      · intro r _ ne
        have hm := (key_eq hf hg hp hi' s h k r).not.mpr (fun h => ne h.1.symm)
        simp [wt,hm]
    · intro q _ ne
      apply total_zero
      intro r _
      have hn : (f.D s q r).2.1 ≠ (f.query k g p x y c).2 := by
        intro eq; exact ne ((radix (dig_lt s (f.Y (q+f.b-r))) hy).mp eq).1
      simp [wt,hn]
  · intro l _ ne
    apply total_zero
    intro i hi
    apply total_zero
    intro z _
    simp [row_eq hf hp hx hc (List.mem_range.mp hi),ne]
end Frame
end MinPlus
