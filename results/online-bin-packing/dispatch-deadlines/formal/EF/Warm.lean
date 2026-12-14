import EF.Account
import EF.Switch

/-! Four forced bins with a reservoir of long-lived tiny items. -/
noncomputable section
namespace OBP.EF.Batch
open Multiset

def tiny (t H q : ℝ) : Item := ⟨t,H,q⟩
def first (t q : ℝ) : Item := ⟨t,t,3*q⟩
def med (t H q : ℝ) : Item := ⟨t,H,1/3+3*q⟩
def sm (t q : ℝ) : Item := ⟨t,t,1/3-q⟩

def warm (N : ℕ) (t H q : ℝ) (xs : List Item) :=
  sm t q :: sm t q :: med t H q :: sm t q :: med t H q :: first t q ::
    (List.replicate (2*N-1) (tiny t H q) ++ xs)

variable {A : Online} {f : Choice} {t H q : ℝ} {xs : List Item} {k N : ℕ}

theorem forced (act : Obeys A f) (ht : 0 ≤ t) (hh : t ≤ H) (g : Ready A xs k t)
    (hn : 13 ≤ N) (hq : 0 < q) (hu : q ≤ 1/39) (he : 1/3=(N:ℝ)*q) :
    Ready A (warm N t H q xs) (k+4) (t+1) := by
  have h1n : 1 ≤ 2*N := by omega
  have grid : (↑(2*N-1):ℝ)*q = 2/3 - q := by
    rw [Nat.cast_sub h1n]; push_cast; linarith
  let x := tiny t H q
  let z := first t q
  let b := med t H q
  let y := sm t q
  let B := z ::ₘ replicate (2*N-1) x
  let D := y ::ₘ ({b} : Bin)
  obtain ⟨p0,h0⟩ := Switch.copies act g ht x rfl hh hq
    (2*N-1) (by omega) (by change (↑(2*N-1):ℝ)*q ≤ 1; linarith)
  have p1 := p0.more (x:=z) ht rfl le_rfl (by dsimp [z,first]; linarith)
    (by dsimp [z,first]; linarith)
  have s1 := act _ _ p1.1
  rw [h0] at s1
  have h1 := s1.only ⟨by rw [Switch.load]; dsimp [x,z,tiny,first]; linarith,
    fun a ha => by rw [(mem_replicate.mp ha).2]; exact hh⟩ (g.2.2.1.block rfl)
  have vb : vol B = 2/3+2*q := by
    unfold B; rw [vol_cons,Switch.load]; dsimp [x,z,tiny,first]; linarith
  have vd : vol D = 2/3+2*q := by simp [D,b,med,y,sm]; ring
  have stop (i : Item) (hi : 1/3-q ≤ i.s) :
      ¬Can B i ∧ ¬Can D i :=
    ⟨fun h => by linarith only [vb,hi,h.1,hq], fun h => by linarith only [vd,hi,h.1,hq]⟩
  obtain ⟨bb,db⟩ := stop b (by dsimp [b,med]; linarith)
  obtain ⟨by',dy⟩ := stop y le_rfl
  have can : Can {b} y := ⟨by simp [b,y,med,sm]; linarith,by simpa [b,y,med,sm]⟩
  have b0 : 0 < b.s := by dsimp [b,med]; linarith
  have b1 : b.s ≤ 1 := by dsimp [b,med]; linarith
  have y0 : 0 < y.s := by dsimp [y,sm]; linarith
  have y1 : y.s ≤ 1 := by dsimp [y,sm]; linarith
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
  have eq : A.run (warm N t H q xs) = {y} :: D :: D :: B :: A.run xs := h6
  have ti : t < t+1 := by linarith
  refine ⟨p6.1,fun i hi => (p6.2 i hi).trans ti.le,?_,?_⟩
  · rw [eq]
    simp only [Dead,List.forall_mem_cons]
    exact ⟨⟨y,by simp,ti⟩,⟨y,by simp [D],ti⟩,⟨y,by simp [D],ti⟩,
      ⟨z,mem_cons.mpr (.inl rfl),ti⟩,g.2.2.1.later ti.le⟩
  rw [eq]; simp only [List.length_cons,g.2.2.2]

theorem Account.increase (w : Account A q H t) (act : Obeys A f)
    (ht : 0 ≤ t) (hh : t ≤ H) (hn : 13 ≤ N) (hq : 0 < q)
    (hu : q ≤ 1/39) (he : 1/3=(N:ℝ)*q) :
    ∃ z : Account A q H (t+1), z.K = w.K+4 ∧ z.R = w.R+1 ∧
      vol w.dust + 1/3 ≤ vol z.dust ∧
      z.score = w.score - 57*q := by
  let x := tiny t H q
  let z := first t q
  let b := med t H q
  let y := sm t q
  let early := y ::ₘ y ::ₘ y ::ₘ ({z} : Bin)
  let row := b ::ₘ b ::ₘ replicate (N-7) x
  let add := replicate (N+6) x
  have g := forced act ht hh w.ready hn hq hu he
  have vr : vol row = 1-q := by
    unfold row
    rw [vol_cons,vol_cons,Switch.load,Nat.cast_sub (by omega : 7 ≤ N)]
    dsimp [b,x,med,tiny]; linarith
  have va : vol add = 1/3+6*q := by
    unfold add; rw [Switch.load]; dsimp [x,tiny]; push_cast; linarith
  have sf : Fits early := by
    refine ⟨?_,t,?_⟩
    · simp [early,y,z,sm,first]; linarith
    simp [Covers,early,y,z,sm,first]
  have span : Spans t H row := by
    unfold row Spans
    rw [forall_mem_cons,forall_mem_cons]
    exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,fun a ha => by
      rw [(mem_replicate.mp ha).2]; exact ⟨le_rfl,le_rfl⟩⟩
  have fuel : Stock t H q add := by
    have u := Uniform.repeat (x:=x) (t:=t) (H:=H) (y:=q) le_rfl le_rfl rfl (N+6)
    exact ⟨u.2.1,u.2.2⟩
  have split : (warm N t H q w.xs : Bin) = (early+w.done) + (row+w.kept) + (add+w.dust) := by
    change y ::ₘ y ::ₘ b ::ₘ y ::ₘ b ::ₘ z ::ₘ
      ((List.replicate (2*N-1) x ++ w.xs : List Item) : Bin) = _
    rw [← coe_add,coe_replicate,w.split,
      show 2*N-1=N-7+(N+6) by omega,replicate_add]
    simp only [early,row,add,← singleton_add]; abel
  let v : Account A q H (t+1) := {
    xs := warm N t H q w.xs, K := w.K+4, B := w.B+1, R := w.R+1
    done := early+w.done, kept := row+w.kept, dust := add+w.dust
    ready := g, split := split, sent := Pack.add sf w.sent
    later := (Late.cons span vr.le w.later).later (by linarith)
    fuel := (fuel.join w.fuel).later (by linarith) }
  refine ⟨v,rfl,rfl,?_,?_⟩
  · change _ ≤ vol (add+w.dust)
    rw [vol_add,va]; linarith
  simp only [v,score,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,vol_add,va]
  ring

theorem Account.multiple (w : Account A q H t) (act : Obeys A f)
    (ht : 0 ≤ t) (hn : 13 ≤ N) (hq : 0 < q)
    (hu : q ≤ 1/39) (he : 1/3=(N:ℝ)*q) (j : ℕ) (hh : t+j ≤ H) :
    ∃ v : Account A q H (t+j), v.K = w.K+4*j ∧ v.R = w.R+j ∧
      vol w.dust + (j:ℝ)/3 ≤ vol v.dust ∧
      v.score = w.score - 57*j*q := by
  induction j with
  | zero => rw [Nat.cast_zero,add_zero]; exact ⟨w,by simp⟩
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc] at hh ⊢
    obtain ⟨u,uk,ur,uf,us⟩ := ih (by linarith)
    obtain ⟨v,vk,vr,vf,vs⟩ := u.increase act (by positivity) (by linarith) hn hq hu he
    exact ⟨v,by omega,by omega,by linarith,by linarith⟩

end OBP.EF.Batch
