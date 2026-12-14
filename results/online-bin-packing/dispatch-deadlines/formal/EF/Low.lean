import EF.High
import EF.Switch

/-! The complementary binary example (p < 249/1000). The first type
of batch is forced for every Any-Fit rule. The second depends on ties. -/
noncomputable section
namespace OBP.EF.Binary.Low
open Multiset

def unit (t H : ℝ) : Item := ⟨t,H,1/1000⟩
def medium (t H : ℝ) : Item := ⟨t,H,335/1000⟩
def urgent (t : ℝ) : Item := ⟨t,t,333/1000⟩
def big (t H : ℝ) : Item := ⟨t,H,370/1000⟩
def small (t H : ℝ) : Item := ⟨t,H,320/1000⟩
def short (t : ℝ) : Item := ⟨t,t,270/1000⟩

def seed (t H : ℝ) (xs : List Item) :=
  urgent t :: urgent t :: medium t H :: urgent t :: medium t H :: unit t t ::
    (List.replicate 667 (unit t H) ++ xs)

def bad (t H : ℝ) (xs : List Item) :=
  unit t t :: big t t :: short t :: big t H :: short t :: big t H ::
    small t H :: small t H :: xs

variable {A : Online} {p t H : ℝ} {xs : List Item} {k : ℕ}

theorem seed_count (act : Obeys A (Tie p)) (ht : 0 ≤ t) (hh : t ≤ H) (g : Ready A xs k t) :
    Ready A (seed t H xs) (k+4) (t+1) := by
  let x := unit t H
  let z := unit t t
  let b := medium t H
  let y := urgent t
  let B := z ::ₘ replicate 667 x
  let D := y ::ₘ ({b} : Bin)
  obtain ⟨p0,h0⟩ := Switch.copies act g ht x rfl hh (by norm_num [x,unit])
    667 (by decide) (by norm_num [x,unit])
  have p1 := p0.more (x:=z) ht rfl le_rfl (by norm_num [z,unit]) (by norm_num [z,unit])
  have s1 := act _ _ p1.1
  rw [h0] at s1
  have h1 := s1.only ⟨by rw [Switch.load]; norm_num [x,z,unit],
    fun a ha => by rw [(mem_replicate.mp ha).2]; exact hh⟩ (g.2.2.1.block rfl)
  have vb : vol B = 668/1000 := by unfold B; rw [vol_cons,Switch.load]; norm_num [x,z,unit]
  have vd : vol D = 668/1000 := by norm_num [D,b,medium,y,urgent]
  have stop (i : Item) (hi : 333/1000 ≤ i.s) :
      ¬Can B i ∧ ¬Can D i :=
    ⟨fun h => by linarith only [vb,hi,h.1], fun h => by linarith only [vd,hi,h.1]⟩
  obtain ⟨bb,db⟩ := stop b (by norm_num [b,medium])
  obtain ⟨by',dy⟩ := stop y le_rfl
  have can : Can {b} y := ⟨by norm_num [b,y,medium,urgent],by simpa [b,y,medium,urgent]⟩
  have b0 : 0 < b.s := by norm_num [b,medium]
  have b1 : b.s ≤ 1 := by norm_num [b,medium]
  have y0 : 0 < y.s := by norm_num [y,urgent]
  have y1 : y.s ≤ 1 := by norm_num [y,urgent]
  have p2 := p1.more (x:=b) ht rfl hh b0 b1
  have s2 := act _ _ p2.1
  rw [h1] at s2
  have h2 := s2.new (List.forall_mem_cons.mpr ⟨bb,g.2.2.1.block rfl⟩)
  have p3 := p2.more (x:=y) ht rfl le_rfl y0 y1
  have s3 := act _ _ p3.1
  rw [h2] at s3
  have h3 := s3.only can (List.forall_mem_cons.mpr ⟨by',g.2.2.1.block rfl⟩)
  have p4 := p3.more (x:=b) ht rfl hh b0 b1
  have s4 := act _ _ p4.1
  rw [h3] at s4
  have h4 := s4.new (List.forall_mem_cons.mpr ⟨db,List.forall_mem_cons.mpr
    ⟨bb,g.2.2.1.block rfl⟩⟩)
  have p5 := p4.more (x:=y) ht rfl le_rfl y0 y1
  have s5 := act _ _ p5.1
  rw [h4] at s5
  have h5 := s5.only can (List.forall_mem_cons.mpr ⟨dy,List.forall_mem_cons.mpr
    ⟨by',g.2.2.1.block rfl⟩⟩)
  have p6 := p5.more (x:=y) ht rfl le_rfl y0 y1
  have s6 := act _ _ p6.1
  rw [h5] at s6
  have h6 := s6.new (List.forall_mem_cons.mpr ⟨dy,List.forall_mem_cons.mpr
    ⟨dy,List.forall_mem_cons.mpr ⟨by',g.2.2.1.block rfl⟩⟩⟩)
  have eq : A.run (seed t H xs) = {y} :: D :: D :: B :: A.run xs := h6
  have ti : t < t+1 := by linarith
  refine ⟨p6.1,fun i hi => (p6.2 i hi).trans ti.le,?_,?_⟩
  · rw [eq]
    simp only [Dead,List.forall_mem_cons]
    exact ⟨⟨y,by simp,ti⟩,⟨y,by simp [D],ti⟩,⟨y,by simp [D],ti⟩,
      ⟨z,mem_cons.mpr (.inl rfl),ti⟩,g.2.2.1.later ti.le⟩
  rw [eq]; simp only [List.length_cons,g.2.2.2]

theorem bad_count (hp : p < 249/1000) (act : Obeys A (Tie p))
    (ht : 0 ≤ t) (hh : t ≤ H) (g : Ready A xs k t) :
    Ready A (bad t H xs) (k+4) (t+1) := by
  let x := small t H
  let z := unit t t
  let b := big t H
  let d := big t t
  let y := short t
  let B := x ::ₘ ({x} : Bin)
  let D := y ::ₘ ({b} : Bin)
  have vb : vol B = 640/1000 := by norm_num [B,x,small]
  have vd : vol D = 640/1000 := by norm_num [D,b,big,y,short]
  have b0 : 0 < b.s := by norm_num [b,big]
  have b1 : b.s ≤ 1 := by norm_num [b,big]
  have y0 : 1/1000 < y.s := by norm_num [y,short]
  have y1 : y.s ≤ 1 := by norm_num [y,short]
  have y2 : 0 < y.s := by norm_num [y,short]
  have x0 : 0 < x.s := by norm_num [x,small]
  have x1 : x.s ≤ 1 := by norm_num [x,small]
  have noB : ¬Can B b := by
    intro h; have hv := h.1; rw [vb] at hv; norm_num [b,big] at hv
  have noD : ¬Can D b := by
    intro h; have hv := h.1; rw [vd] at hv; norm_num [b,big] at hv
  have bx : ¬Small p B := by simp [Small,B,x,small]; linarith
  have dx : ¬Small p D := by
    simp [Small,D,b,big,y,short]; constructor <;> linarith
  have dz : ¬Small p {d} := by simp [Small,d,big]; linarith
  have can : Can {b} y := ⟨by norm_num [b,y,big,short],by simpa [b,y,big,short]⟩
  have p0 : Prefix xs t := ⟨g.1,g.2.1⟩
  have p1 := p0.more (x:=x) ht rfl hh x0 x1
  have h1 := (act _ _ p1.1).new (g.2.2.1.block rfl)
  have p2 := p1.more (x:=x) ht rfl hh x0 x1
  have s2 := act _ _ p2.1
  rw [h1] at s2
  have h2 := s2.only ⟨by norm_num [x,small],by simpa [x,small]⟩ (g.2.2.1.block rfl)
  have p3 := p2.more (x:=b) ht rfl hh b0 b1
  have s3 := act _ _ p3.1
  rw [h2] at s3
  have h3 := s3.new (List.forall_mem_cons.mpr ⟨noB,g.2.2.1.block rfl⟩)
  have p4 := p3.more (x:=y) ht rfl le_rfl y2 y1
  have s4 := act _ _ p4.1
  rw [h3] at s4
  have h4 := front s4 can y0 (List.forall_mem_cons.mpr ⟨fun _ h => (bx h).elim,
    fun a ha ha' => (g.2.2.1.block rfl a ha ha').elim⟩)
  have p5 := p4.more (x:=b) ht rfl hh b0 b1
  have s5 := act _ _ p5.1
  rw [h4] at s5
  have h5 := s5.new (List.forall_mem_cons.mpr ⟨noD,List.forall_mem_cons.mpr
    ⟨noB,g.2.2.1.block rfl⟩⟩)
  have p6 := p5.more (x:=y) ht rfl le_rfl y2 y1
  have s6 := act _ _ p6.1
  rw [h5] at s6
  have h6 := front s6 can y0 (List.forall_mem_cons.mpr ⟨fun _ h => (dx h).elim,
    List.forall_mem_cons.mpr ⟨fun _ h => (bx h).elim,fun a ha ha' =>
      (g.2.2.1.block rfl a ha ha').elim⟩⟩)
  have p7 := p6.more (x:=d) ht rfl le_rfl b0 b1
  have s7 := act _ _ p7.1
  rw [h6] at s7
  have nd : ¬Can D d := noD
  have nb : ¬Can B d := noB
  have h7 := s7.new (List.forall_mem_cons.mpr ⟨nd,List.forall_mem_cons.mpr
    ⟨nd,List.forall_mem_cons.mpr ⟨nb,g.2.2.1.block rfl⟩⟩⟩)
  have p8 := p7.more (x:=z) ht rfl le_rfl (by norm_num [z,unit]) (by norm_num [z,unit])
  have s8 := act _ _ p8.1
  rw [h7] at s8
  have cz : Can B z := ⟨by rw [vb]; norm_num [z,unit],by simpa [B,z,unit,x,small]⟩
  have eq : A.run (bad t H xs) = {d} :: D :: D :: (z ::ₘ B) :: A.run xs :=
    back (l:=[{d},D,D]) s8 cz le_rfl (by simp [dz,dx]) (g.2.2.1.block rfl)
  have ti : t < t+1 := by linarith
  refine ⟨p8.1,fun i hi => (p8.2 i hi).trans ti.le,?_,?_⟩
  · rw [eq]
    simp only [Dead,List.forall_mem_cons]
    exact ⟨⟨d,by simp,ti⟩,⟨y,by simp [D],ti⟩,⟨y,by simp [D],ti⟩,
      ⟨z,by simp,ti⟩,g.2.2.1.later ti.le⟩
  simp [eq,g.2.2.2]

end OBP.EF.Binary.Low
