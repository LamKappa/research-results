import StaticCore.BitSerial

namespace OnlineRTSP.Stack

theorem unwind_into (l t x r b k y : Bits) {n s}
    (tail : Steps (unwind false) ⟨pack (bitsTree (l++t))++x,r,b,k,y⟩ n s) :
    Steps (unwind false) ⟨pack (bitsTree t)++x,r,save l b,k,y⟩
      (unwindTime false l-1+n) s := by
  induction l generalizing t b n with
  | nil => rw [unwindTime,Nat.sub_self,Nat.zero_add];exact tail
  | cons u us ih =>
    rw [save,unwindTime]
    let X := pack (bitsTree (us++t))++x
    have w : Steps (unpackBit false u) ⟨X,r,b,k,y⟩ (widthOne false u)
        ⟨pack (bitsTree (u::us++t))++x,r,b,k,y⟩ := by
      simp only [List.cons_append,tree_cons,pack,List.append_assoc]
      exact push_ok (true::pack (bit u)) X r b k y
    have next : Steps (unwind false) ⟨X,r,true::u::b,k,y⟩ (widthOne false u+1+n+1) s := by
      apply Steps.more (l:=u::b) rfl _ tail
      cases u
      · exact .no (l:=b) rfl w
      · exact .yes (l:=b) rfl w
    have m : 1 ≤ unwindTime false us := by cases us <;> rw [unwindTime] <;> omega
    rw [show unwindTime false us+(widthOne false u+1)+1-1+n=
        unwindTime false us-1+(widthOne false u+1+n+1) by omega]
    exact ih t (true::u::b) next

def literal := Code.seq (readTree false) (.seq (.put .main false) (unwind false))

theorem literal_ok (u : Expr) :
    Trans literal u (bitsTree (pack u)) (scanCost u+4+(1+unwindTime false (pack u))) := by
  intro x r b k y
  have e : Steps (unwind false) ⟨pack (bitsTree (pack u++[]))++x,r,false::b,k,y⟩ 1
      ⟨pack (bitsTree (pack u))++x,r,b,k,y⟩ := by
    rw [List.append_nil];exact .endZero (l:=b) rfl
  have t := unwind_into (pack u) [] x r (false::b) k y e
  rw [Nat.sub_add_cancel (show 1 ≤ unwindTime false (pack u) by
    cases pack u <;> rw [unwindTime] <;> omega)] at t
  exact .seq (scan_tree false u x r b k y) (.seq (.put _ .main false) t)

theorem pack_decodes {u v : Expr} {a b : Bits} (h : pack u++a=pack v++b) : u=v ∧ a=b := by
  induction u generalizing v a b with
  | tip => cases v <;> simp [pack] at * <;> assumption
  | node x w ix iw =>
    cases v with
    | tip => simp [pack] at h
    | node y z =>
      simp only [pack,List.cons_append,List.append_assoc,List.cons.injEq] at h
      obtain ⟨rfl,t⟩ := ix h.2
      obtain ⟨rfl,rfl⟩ := iw t
      exact ⟨rfl,rfl⟩

end OnlineRTSP.Stack

namespace OnlineRTSP.Bit
open Stack

theorem Ready.serial {I A : Type} [Codec A] {n : I → Nat} {s : I → Expr} {v : I → A}
    (h : Ready n s v) : Ready n s (fun i => pack (encode (v i))) := by
  apply PT.seq h
  obtain ⟨p,b⟩ := h.bound
  refine ⟨literal,17*p+7,fun i => ⟨_,literal_ok _,?_⟩⟩
  let x := encode (v i)
  change weight x+weight (bitsTree (pack x))+(scanCost x+4+(1+unwindTime false (pack x))) ≤
    17*p.atN (n i)+7
  have := scanCost_le x
  have := unwind_bound false (pack x)
  have := (tree_width (pack x)).2
  have bd : weight x ≤ p.atN (n i) := b i
  unfold weight at *
  omega

theorem encoding_inj {x y : Expr} (h : pack x=pack y) : x=y :=
  (pack_decodes (a:=[]) (b:=[]) (by rw [h])).1

theorem bits_inj {x y : Bits} :
    (x.length=y.length ∧ unLittle x=unLittle y) ↔ x=y := by
  constructor
  · rintro ⟨len,e⟩
    rw [←little_of_bits x,e,len,little_of_bits]
  · rintro rfl;exact ⟨rfl,rfl⟩

theorem Ready.exprEq {I : Type} {n : I → Nat} {s : I → Expr} {x y : I → Expr}
    (h : Ready n s x) (g : Ready n s y) : Ready n s (fun i => decide (x i=y i)) := by
  have a := h.serial
  have b := g.serial
  apply ((a.length.eq b.length).and (a.unLittle.eq b.unLittle)).same
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,bits_inj]
  exact ⟨fun e => encoding_inj e,fun e => by rw [e]⟩

end OnlineRTSP.Bit
