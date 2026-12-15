import RealT4.Stream

namespace RealT4.Machine

variable {E X Y : Type} [Fmt E] [Fmt X] [Fmt Y]

def selectStep (p : Code (E × X) (Bool × Y)) : Code (E × X × List Y) (List Y) :=
  .bind (.seq (.gate (.pair L (.fst R))) p)
    (.gate (.branch (.fst R) (.cons (.snd R) (.snd (.snd L))) (.snd (.snd L))))

def selectP (p : Code (E × X) (Bool × Y)) : Code (E × List X) (List Y) :=
  .seq (.gate (.pair L (.pair R .nil))) (foldrP (selectStep p))

theorem select_runs {M B : ℕ} {p : Code (E × X) (Bool × Y)} {e : E}
    (xs : List X) (f : X → Bool) (g : X → Y)
    (each : ∀ x ∈ xs, ∃ y, Runs M p (e,x) (f x,y) B ∧ (f x=true → y=g x)) :
    Runs M (selectP p) (e,xs) ((xs.filter f).map g) (45+xs.length*(B+48)) := by
  let v (l : List X) := (l.filter f).map g
  have step : ∀ x l, (x::l).Sublist xs →
      Runs M (selectStep p) (e,x,v l) (v (x::l)) (B+30) := by
    intro x l hs
    obtain ⟨y,hr,hg⟩ := each x (hs.subset (by simp))
    apply Runs.bind (y:=(f x,y)) (a:=B+7) (b:=21)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 6)) hr (by omega)
    · refine .gate ?_ ?_ (by simp [Gate.size])
      · change (if f x then y::v l else v l) = _
        by_cases he : f x=true
        · simp [he,hg he,v]
        · simp [he,v]
      · simp [Gate.safe,ite_self]
    · omega
  have h := foldr_runs e xs v _ step
  exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 12)) h
    (by rw [show B+30+18 = B+48 by omega];omega)

end RealT4.Machine
