import RP.SF167.MultiWindow
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {I J V : Type} [DecidableEq I] {m n : ℕ} {d e : J}
    {P M R l : List J} {f : J → Note I}


abbrev Memory (J : Type) (m : ℕ) := Fin m → Option J

def shift (f : J → Note I) (d : J) (w : Memory J m) : Memory J m :=
  if (f d).keys.Nonempty then
    fun k => if k.val = 0 then some d else w ⟨k.val-1,by omega⟩
  else w

def Accept (f : J → Note I) (w : Memory J m) (d : J) :=
  ∀ k e, w k = some e → Disjoint (f e).keys (f d).keys

inductive Guard (f : J → Note I) : Memory J m → List J → Prop
  | empty (w) : Guard f w []
  | cons {w : Memory J m} {d : J} {l : List J} (ok : Accept f w d)
      (rest : Guard f (shift f d w) l) : Guard f w (d::l)

def waitAge (f : J → Note I) (l : List J) := depthKey (l.map f)

variable {w : Memory J m}

omit [DecidableEq I] in
theorem Guard.further (h : Guard f w (P ++ R)) :
    ∃ z : Memory J m, Guard f z R := by
  induction P generalizing w with
  | nil => exact ⟨_,h⟩
  | cons d P ih =>
    cases h with
    | cons _ h => exact ih h

omit [DecidableEq I] in
theorem Guard.noticed (h : Guard f w (M ++ e::R)) (k : ℕ) (hk : k+waitAge f M < m)
    (hseen : w ⟨k,by omega⟩ = some d) : Disjoint (f d).keys (f e).keys := by
  induction M generalizing w k with
  | nil =>
    cases h with
    | cons ha _ => exact ha _ d hseen
  | cons j l ih =>
    cases h with
    | cons _ h =>
      have he : waitAge f (j::l) = (if (f j).keys.Nonempty then 1 else 0) + waitAge f l := by
        rw [waitAge,List.map_cons,depthKey,waitAge]
      rw [he] at hk
      by_cases hz : (f j).keys.Nonempty
      · rw [ite_eq_left hz] at hk
        apply ih h (k+1) (by omega)
        simp [shift,hz,hseen]
      · rw [ite_eq_right hz] at hk
        apply ih h k (by omega)
        simpa [shift,hz] using hseen

omit [DecidableEq I] in
theorem Guard.distance (h : Guard f w (P ++ d::(M ++ e::R)))
    (hn : ¬Disjoint (f d).keys (f e).keys) : m ≤ waitAge f M := by
  obtain ⟨z,hz⟩ := h.further
  cases hz with
  | cons _ hz' =>
    by_contra! h
    have hd : (f d).keys.Nonempty := by
      obtain ⟨i,hi,_⟩ := not_disjoint_iff.mp hn
      exact ⟨i,hi⟩
    exact hn (hz'.noticed 0 (by omega) (by simp [shift,hd]))

omit [DecidableEq I] in
theorem map_head {J I : Type} {f : J → I} {l : List J} {u : I} {A B : List I}
    (h : l.map f = A ++ u::B) :
    ∃ p d r, l=p++d::r ∧ A=p.map f ∧ u=f d ∧ B=r.map f := by
  induction A generalizing l with
  | nil =>
    cases l with
    | nil => simp at h
    | cons d r =>
      obtain ⟨hu,hb⟩ := List.cons.inj h
      exact ⟨[],d,r,rfl,rfl,hu.symm,hb.symm⟩
  | cons a A ih =>
    cases l with
    | nil => simp at h
    | cons d r =>
      obtain ⟨ha,hr⟩ := List.cons.inj h
      obtain ⟨p,x,q,h1,h2,h3,h4⟩ := ih hr
      exact ⟨d::p,x,q,by simp [h1],by simp [ha,h2],h3,h4⟩

omit [DecidableEq I] in
theorem Guard.window (h : Guard f w l) : Window m (l.map f) := by
  intro P d M e R he hn
  obtain ⟨p,D,r,rfl,rfl,rfl,h'⟩ := map_head he
  obtain ⟨q,E,s,rfl,rfl,rfl,rfl⟩ := map_head h'.symm
  exact h.distance hn

end
end R67.Parcel
