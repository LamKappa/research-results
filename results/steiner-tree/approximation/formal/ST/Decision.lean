import ST.Discount
/-! A structural decision can be made using only the ORIGINAL demand.
Proof of payment is robust to the alternatives later selected by the graph. -/
namespace ST.Deal

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  e : Bool
  deriving DecidableEq, Repr

def Flags.count (r : Flags) : ℕ := r.a.toNat + r.b.toNat + r.c.toNat + r.e.toNat

inductive Instruction where
  | none | swap | slip | pivot
  deriving DecidableEq, Repr

inductive Outcome where
  | plain | restoreC | restoreE | slide | back | remap
  deriving DecidableEq, Repr

def fits : Instruction → Outcome → Prop
  | .none,q => q = .plain
  | .swap,q => q = .restoreC ∨ q = .restoreE
  | .slip,q => q = .slide
  | .pivot,q => q = .back ∨ q = .remap

inductive Source where
  | zero | left | right | swapC | swapE | slide | back | turn
  deriving DecidableEq, Repr

def possible (r : Flags) (o : Outcome) : Source → Prop
  | .zero => o = .plain
  | .left => o = .plain ∧ 2 ≤ r.a.toNat + r.b.toNat + r.c.toNat
  | .right => o = .plain ∧ r.a ∧ r.e
  | .swapC => o = .restoreC ∧ r = ⟨false,false,true,true⟩
  | .swapE => o = .restoreE ∧ r = ⟨false,false,true,true⟩
  | .slide => o = .slide ∧ r = ⟨false,false,true,false⟩
  | .back => o = .back ∧ r = ⟨true,false,false,false⟩
  | .turn => o = .remap ∧ r = ⟨true,false,false,false⟩

noncomputable section
def benefit (v : Book) : Source → ℝ
  | .zero => 0
  | .left => g v
  | .right => gr v
  | .swapC => M0 v
  | .swapE => N0 v
  | .slide => slip v
  | .back => back v
  | .turn => turn v

def extraBid (d : ℕ) (v : Book) (r : Flags) :=
  (if r.a then payA d v else 0) + (if r.c then payC d v else 0)
    - (r.count:ℝ)*f d v

def need (d : ℕ) (v : Book) (r : Flags) := extraBid d v r + f d v

/-- Extra prices are used only for a live (strictly positive) discount. -/
def Invoke (v : Book) (r : Flags) (i : Instruction) : Prop :=
  match i with
  | .none => True
  | .swap => r = ⟨false,false,true,true⟩
  | .slip => r = ⟨false,false,true,false⟩
  | .pivot => r = ⟨true,false,false,false⟩ ∧ 0 < v .u

def Can (d : ℕ) (v : Book) (r : Flags) :=
  ∃ i : Instruction, Invoke v r i ∧
    ∀ o, fits i o → ∃ src, possible r o src ∧ need d v r ≤ benefit v src

variable {v : Book} {r : Flags} {d : ℕ}

theorem plain {src} (ok : possible r .plain src) (le : need d v r ≤ benefit v src) :
    Can d v r := ⟨.none,trivial,fun _ h => h.symm ▸ ⟨src,ok,le⟩⟩

theorem Live.many (s : Live d v) (r : Flags)
    (k : 2 ≤ r.a.toNat + r.b.toNat + r.c.toNat) : Can d v r := by
  apply plain (src:=.left) ⟨rfl,k⟩
  have h1 : (if r.a then payA d v else 0) ≤ payA d v := by
    split
    · exact le_rfl
    exact payA_nn s.toSound d
  have h2 : (if r.c then payC d v else 0) ≤ payC d v := by
    split
    · exact le_rfl
    exact payC_nn d v
  have n : (2:ℝ) ≤ r.count := by exact_mod_cast (show 2 ≤ r.count by unfold Flags.count;omega)
  change need d v r ≤ g v
  unfold need extraBid
  linarith [mul_le_mul_of_nonneg_right n s.pos.le,allocation d v,s.lo]

theorem Live.singleC (s : Live d v) : Can d v ⟨false,false,true,false⟩ := by
  refine ⟨.slip,rfl,fun o h => ?_⟩
  change o = .slide at h
  subst o
  refine ⟨.slide,⟨rfl,rfl⟩,?_⟩
  norm_num [need,extraBid,Flags.count,benefit]
  linarith [payC_le s.toSound d,s.sl]

theorem Live.doubleC (s : Live d v) : Can d v ⟨false,false,true,true⟩ := by
  rcases (payC_nn d v).eq_or_lt with z|p
  · apply plain (src:=.zero) rfl
    norm_num [need,extraBid,Flags.count,benefit]
    linarith [s.pos]
  refine ⟨.swap,rfl,fun o h => ?_⟩
  change o = .restoreC ∨ o = .restoreE at h
  rcases h with rfl|rfl
  · refine ⟨.swapC,⟨rfl,rfl⟩,?_⟩
    norm_num [need,extraBid,Flags.count,benefit]
    linarith [(s.swap p).1]
  refine ⟨.swapE,⟨rfl,rfl⟩,?_⟩
  norm_num [need,extraBid,Flags.count,benefit]
  linarith [(s.swap p).2]

theorem Live.doubleA (s : Live d v) : Can d v ⟨true,false,false,true⟩ := by
  apply plain (src:=.right) ⟨rfl,rfl,rfl⟩
  norm_num [need,extraBid,Flags.count,benefit]
  linarith [s.double_right]

theorem Live.singleA (s : Live d v) : Can d v ⟨true,false,false,false⟩ := by
  rcases (payA_nn s.toSound d).eq_or_lt with z|p
  · apply plain (src:=.zero) rfl
    norm_num [need,extraBid,Flags.count,benefit]
    linarith
  obtain ⟨w,t,u⟩ := s.pivot p
  refine ⟨.pivot,⟨rfl,u⟩,fun o h => ?_⟩
  change o = .back ∨ o = .remap at h
  rcases h with rfl|rfl
  · refine ⟨.back,⟨rfl,rfl⟩,?_⟩
    norm_num [need,extraBid,Flags.count,benefit]
    linarith
  refine ⟨.turn,⟨rfl,rfl⟩,?_⟩
  norm_num [need,extraBid,Flags.count,benefit]
  linarith

theorem Live.plan (s : Live d v) (r : Flags) (hr : 0<r.count) : Can d v r := by
  by_cases k : 2 ≤ r.a.toNat + r.b.toNat + r.c.toNat
  · exact s.many r k
  by_cases none : r.a = false ∧ r.c = false
  · apply plain (src:=.zero) rfl
    have n : (1:ℝ) ≤ r.count := by exact_mod_cast hr
    simp only [need,extraBid,benefit,none.1,none.2,Bool.false_eq_true,ite_false]
    linarith [mul_le_mul_of_nonneg_right n s.pos.le]
  have p : r = ⟨true,false,false,false⟩ ∨ r = ⟨false,false,true,false⟩ ∨
      r = ⟨true,false,false,true⟩ ∨ r = ⟨false,false,true,true⟩ := by
    obtain ⟨a,b,c,e⟩ := r
    cases a <;> cases b <;> cases c <;> cases e <;> simp_all [Flags.count]
  rcases p with rfl|rfl|rfl|rfl
  · exact s.singleA
  · exact s.singleC
  · exact s.doubleA
  exact s.doubleC

end
end ST.Deal
