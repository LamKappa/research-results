import Candidate.ClockBilling
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}


def noticedLater (f : V → V) (H : List V) (look : V → Rat) (z : V × Rat) :=
  f z.1 ∈ H ∧ look (f z.1) < z.2

omit [DecidableEq V] in
theorem first_alarm (flag : V × Rat → Prop) (p : List (V × Rat)) :
    (∀ z ∈ p, ¬flag z) ∨
      ∃ l a u, p=l++a::u ∧ (∀ z ∈ l, ¬flag z) ∧ flag a := by
  classical
  induction p with
  | nil => left;simp
  | cons a p ih =>
    by_cases h : flag a
    · exact .inr ⟨[],a,p,rfl,by simp,h⟩
    rcases ih with j|⟨l,v,u,p0,k,z⟩
    · exact .inl (List.forall_mem_cons.mpr ⟨h,j⟩)
    · exact .inr ⟨a::l,v,u,by rw [p0,List.cons_append],List.forall_mem_cons.mpr ⟨h,k⟩,z⟩

omit [DecidableEq V] in
theorem Dated.pin (clock : Dated d r pool o C p) (full : ∀ v, v ∈ pool)
    (obs : 0 ≤ time) (unseen : time<r x) : ∃ z ∈ p, z.1=x ∧ time<z.2 := by
  have v := clock.complete.symm.subset (full x)
  rcases List.mem_cons.mp v with eq|m
  · have := clock.depot;grind
  obtain ⟨z,k,e⟩ := List.mem_map.mp m
  have q := (next_later clock.chronology z (List.mem_append_left _ k)).2
  exact ⟨z,k,e,by grind⟩

omit [DecidableEq V] in
theorem split_follow (q : Follows d r (v::(prior++tail))) {z : V × Rat}
    (e : tail=z::p) : Follows d r (z::p) := by
  subst tail
  induction prior generalizing v with
  | nil => exact q.2.2
  | cons a l ih => exact ih (v:=a) q.2.2

omit [DecidableEq V] in
theorem clock_suffix (clock : Dated d r pool o C p) (eq : p=prior++v::tail) :
    v.2+length d v.1 (roadList o tail) ≤ C := by
  have q := clock.chronology
  rw [eq,List.append_assoc,List.cons_append] at q
  have z := split_follow (prior:=prior) q (z:=v) rfl
  have m := time_budget (x:=v.1) (t:=v.2) z
  rw [List.map_append] at m;exact m

omit [DecidableEq V] in
theorem behind_stamp (o : V) (eq : p=prior++v::tail) :
    (moves v.1 (roadList o tail)).Sublist (moves o (roadList o p)) := by
  refine behind o (roadList o p) v.1 (o::prior.map Prod.fst) (roadList o tail) ?_
  rw [eq];simp [roadList]

def timesDue (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V)
    (H : List V) (look : V → Rat) (p : List (V × Rat)) (a : Ball V) :=
  let x := center d se t o a
  if x ∈ H then younger d se t o p (look x) a else 0

theorem bill_suffix (clock : Dated d r pool o C p) (eq : p=prior++tail)
    (no : ∀ z ∈ prior, ¬noticedLater (project d se t o) H look z) (a : Ball V) :
    timesDue d se t o H look p a =
      if center d se t o a ∈ H then timedBill d se t o (look (center d se t o a)) a tail else 0 := by
  dsimp only [timesDue];split
  · rename_i see
    rw [←by_time _ _ _ _ _ _ (chrono (o,0) clock.chronology),eq]
    apply drop_zero
    intro z m u
    have v := no _ m
    unfold noticedLater at v;rw [project_eq u] at v;grind
  · rfl

end OnlineRTSP.Geo
