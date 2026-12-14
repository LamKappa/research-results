import EF.Binary

/-! For p ≥ 249/1000, one urgent batch and 75 point windows. -/
noncomputable section
namespace OBP.EF.Binary
open Multiset

def Repeatable (A : Online) (c o : ℕ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ xs k, Ready A xs k t →
    ∃ ys u, t ≤ u ∧ Ready A ys (k+c) u ∧ ∃ r : Bin, (ys : Bin) = (xs : Bin) + r ∧ Full o r

namespace High

def x (t H : ℝ) : Item := ⟨t,H,498/1000⟩
def y (t H : ℝ) : Item := ⟨t,H,249/1000⟩
def z (t : ℝ) : Item := ⟨t,t,10/1000⟩

def wave (t H : ℝ) : ℕ → List Item → List Item
  | 0, xs => xs
  | i+1, xs => z t :: y t H :: x t H :: wave t H i xs

def Clear (l : List Bin) (t : ℝ) :=
  (∀ b ∈ l, 757/1000 ≤ vol b ∨ ∃ a ∈ b, a.d < t) ∧ Dead l (t+1)

theorem Clear.blocks {l : List Bin} {t : ℝ} (h : Clear l t) {i : Item}
    (ha : i.a = t) (hs : 249/1000 ≤ i.s) : ∀ b ∈ l, ¬Can b i := by
  intro b hb can
  rcases h.1 b hb with hv|⟨a,hm,hd⟩
  · linarith [can.1]
  linarith [can.2 a hm]

variable {A : Online} {p t H : ℝ} {xs : List Item} {k : ℕ}

theorem wave_count (hp : 249/1000 ≤ p) (act : Obeys A (Tie p))
    (ht : 0 ≤ t) (hh : t ≤ H) (g : Ready A xs k t) (n : ℕ) :
    Prefix (wave t H n xs) t ∧ Clear (A.run (wave t H n xs)) t ∧
      (A.run (wave t H n xs)).length = k+n := by
  induction n with
  | zero =>
    rw [wave,Nat.add_zero]
    exact ⟨⟨g.1,g.2.1⟩,⟨fun b hb => .inr (g.2.2.1 b hb),g.2.2.1.later (by linarith)⟩,g.2.2.2⟩
  | succ n ih =>
    obtain ⟨pre,clear,len⟩ := ih
    have h1 := pre.more (x:=x t H) ht rfl hh (by norm_num [x]) (by norm_num [x])
    have h2 := h1.more (x:=y t H) ht rfl hh (by norm_num [y]) (by norm_num [y])
    have h3 := h2.more (x:=z t) ht rfl le_rfl (by norm_num [z]) (by norm_num [z])
    have e1 := (act _ _ h1.1).new (clear.blocks rfl (by norm_num [x]))
    have s2 := act _ _ h2.1
    rw [e1] at s2
    have e2 := s2.only ⟨by norm_num [x,y],by simpa [x,y]⟩ (clear.blocks rfl le_rfl)
    have s3 := act _ _ h3.1
    rw [e2] at s3
    have e3 := front s3 ⟨by norm_num [x,y,z],by simp [x,y,z,hh]⟩ (by norm_num [z])
      (fun _ _ _ _ => ⟨y t H,by simp,hp⟩)
    rw [wave,e3]
    refine ⟨h3,⟨List.forall_mem_cons.mpr ⟨.inl ?_,clear.1⟩,
      List.forall_mem_cons.mpr ⟨⟨z t,by simp,by simp [z]⟩,clear.2⟩⟩,?_⟩
    · norm_num [x,y,z]
    simp [len,Nat.add_assoc]

theorem wave_split (n : ℕ) (t H : ℝ) (xs : List Item) :
    (wave t H n xs : Bin) = (xs : Bin) +
      (replicate n (z t) + (replicate n (x t H) + replicate n (y t H))) := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    change z t ::ₘ y t H ::ₘ x t H ::ₘ (wave t H n xs : Bin) = _
    rw [ih,replicate_succ,replicate_succ,replicate_succ]
    simp only [← singleton_add,add_assoc,add_comm,add_left_comm]

theorem reserves (t H : ℝ) :
    Full 1 (replicate 100 (z t)) ∧
    Rows (t+1) H (1-4/1000) 75 (replicate 100 (x t H) + replicate 100 (y t H)) := by
  have hx : Uniform (t+1) H (498/1000) 100 (replicate 100 (x t H)) :=
    .repeat (by simp [x]) le_rfl rfl _
  have hy : Uniform (t+1) H (249/1000) (50*2) (replicate 100 (y t H)) :=
    .repeat (by simp [y]) le_rfl rfl _
  constructor
  · apply Full.single (t:=t)
    · intro a ha; rw [(mem_replicate.mp ha).2]; exact ⟨le_rfl,le_rfl⟩
    rw [vol,map_replicate,sum_replicate,nsmul_eq_mul]; norm_num [z]
  obtain ⟨a,b,he,ha,hb⟩ := uniform_split (n:=50*1) (k:=25*2) hx
  have r := ha.rows.overlay hy.rows
  have s := hb.rows
  have h1 : (↑(1:ℕ):ℝ)*(498/1000)+ ↑(2:ℕ)*(249/1000)=1-4/1000 := by norm_num
  have h2 : (↑(2:ℕ):ℝ)*(498/1000)=1-4/1000 := by norm_num
  rw [h1] at r
  rw [h2] at s
  rw [he,add_right_comm]
  exact r.join s

theorem repeatable (hp : 249/1000 ≤ p) (act : Obeys A (Tie p)) : Repeatable A 175 76 := by
  intro t ht xs k g
  let H := t+1+75
  have hh : t ≤ H := by dsimp [H]; linarith
  obtain ⟨pre,clear,len⟩ := wave_count hp act ht hh g 100
  have w : Ready A (wave t H 100 xs) (k+100) (t+1) :=
    ⟨pre.1,fun a ha => (pre.2 a ha).trans (by linarith),clear.2,len⟩
  have onl := w.points act (by linarith) (e:=4/1000) (by norm_num) (by norm_num) 75
  obtain ⟨o,ho,co,po⟩ := split_points (e:=4/1000) (wave t H 100 xs) 75
    (show t+1+↑(75:ℕ) ≤ H by norm_num [H])
  obtain ⟨f,r⟩ := reserves t H
  refine ⟨_,_,by push_cast; linarith, onl,_,?_, f.add (r.finish co po)⟩
  rw [ho,wave_split]
  simp only [add_assoc]

end High
end OBP.EF.Binary
