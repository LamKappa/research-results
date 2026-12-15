import RealT4.Memory
import RealT4.Chips

namespace RealT4.Machine.Tree

variable {Y : Type} [Fmt Y]
abbrev Loc (Y : Type) := ℕ × ℕ × Tree Y
abbrev Focus (Y : Type) := Loc Y × ℕ × Zipper Y

def downGate : Gate (Focus Y) (Zipper Y) :=
  let z : Gate (Focus Y) (Zipper Y) := state
  let j := z.fst
  let t := z.snd.fst
  let a := z.snd.snd
  let parity := Gate.eqn (.nat .mod j (.lit 2)) (.lit 0)
  .pair (.nat .div j (.lit 2)) (.pair (.branch parity t.left t.right)
    (.cons (.pair j (.branch parity t.right t.left)) a))

def pathP : Code (Loc Y) (Zipper Y) :=
  .loop L (.pair (.fst R) (.pair (.snd R) .nil)) (.gate downGate)

theorem down_val (x : Focus Y) : downGate.val x = descend x.2.2 := by
  change (x.2.2.1/2,
    if decide (x.2.2.1%2=0) then x.2.2.2.1.left else x.2.2.2.1.right,
    (x.2.2.1,if decide (x.2.2.1%2=0) then x.2.2.2.1.right else x.2.2.2.1.left)::x.2.2.2.2)
      = _
  simp [descend]; split <;> rfl

theorem pathP_runs {M h j : ℕ} (t : Tree Y)
    (h₂ : 2 ≤ M) (hh : h ≤ M) (hj : j ≤ M) :
    Runs M pathP (h,j,t) (path (j,t,[]) h) (20+h*100) := by
  apply Runs.loop (path (j,t,[])) (fun _ => 97)
  · rfl
  · exact hh
  · rfl
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i _
    refine .gate (down_val _) ?_ (by simp [downGate, Gate.size])
    have le : (path (j,t,[]) i).1 ≤ M := (path_size _ i).1.trans hj
    have hb : (path (j,t,[]) i).1.div 2 ≤ M := (Nat.div_le_self _ _).trans le
    have hm : (path (j,t,[]) i).1.mod 2 ≤ M := (Nat.mod_le _ _).trans le
    simp [downGate,Gate.safe,Gate.val,Arith.act,h₂,hb,hm]
    change if decide ((path (j,t,[]) i).1%2=0) then True else True
    split <;> trivial
  · simp [Gate.size]

def closeGate : Gate (ℕ × (ℕ × Tree Y) × Tree Y) (Tree Y) :=
  .branch (.eqn (.nat .mod (.fst (.fst R)) (.lit 2)) (.lit 0))
          (.node (.snd R) (.snd (.fst R))) (.node (.snd (.fst R)) (.snd R))

theorem up_runs {M : ℕ} (es : Trail Y) (t : Tree Y) (h₂ : 2 ≤ M) :
    Runs M (.scan (.gate closeGate)) (0,es,t) (up es t) (1+es.length*60) := by
  induction es generalizing t with
  | nil => exact .scanNil le_rfl
  | cons e es ih =>
    refine Runs.scanCons (b:=55) (z:=close t e) ?_ (ih _) ?_
    · refine .gate ?_ ?_ (by simp [closeGate, Gate.size])
      · change (if decide (e.1%2=0) then Tree.node t e.2 else Tree.node e.2 t) = _
        simp [close]
      · have : e.1.mod 2 ≤ M := (Nat.mod_lt _ (show 0<2 by decide)).le.trans h₂
        simp [closeGate,Gate.safe,Gate.val,Arith.act,h₂,this,ite_self]
    · simp [Nat.add_mul]; omega

def fetchP : Code (Loc Y × Y) Y :=
  .bind (.seq (.gate L) pathP)
    (.gate (.get (.fst (.snd R)) (.snd L)))
def writeP : Code (Loc Y × Y) (Tree Y) :=
  .bind (.seq (.gate L) pathP)
    (.seq (.gate (.pair (.lit 0) (.pair (.snd (.snd R)) (.tip (.snd L)))))
      (.scan (.gate closeGate)))

theorem fetchP_runs {M h j : ℕ} (t : Tree Y) (d : Y)
    (h₂ : 2 ≤ M) (hh : h ≤ M) (hj : j ≤ M) :
    Runs M fetchP ((h,j,t),d) (fetch h j t d) (40+h*100) := by
  apply Runs.bind (y:=path (j,t,[]) h) (a:=23+h*100) (b:=10)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
      (pathP_runs t h₂ hh hj) (by omega)
  · exact .gate (path_read (j,t,[]) h d) (by simp [Gate.safe]) (by simp [Gate.size])
  · omega

theorem writeP_runs {M h j : ℕ} (t : Tree Y) (y : Y)
    (h₂ : 2 ≤ M) (hh : h ≤ M) (hj : j ≤ M) :
    Runs M writeP ((h,j,t),y) (write h j y t) (50+h*160) := by
  apply Runs.bind (y:=path (j,t,[]) h) (a:=23+h*100) (b:=23+h*60)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
      (pathP_runs t h₂ hh hj) (by omega)
  · apply Runs.seq (y:=(0,(path (j,t,[]) h).2.2,Tree.tip y)) (a:=20) (b:=1+h*60)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · have ht := up_runs (path (j,t,[]) h).2.2 (.tip y) h₂
      rw [path_write, (path_size _ _).2] at ht
      simpa [up] using ht
    · omega
  · omega

end RealT4.Machine.Tree
