import RealT4.Deterministic

/-!
Read the answers from the machine without an existential choice of a decoded
list. The final pointer chain is traversed once. Its width and the extra linear
time below are included in the public bounds.
-/
namespace RealT4.Print
open RealT4.Board RealT4.Machine RealT4.Machine.Phys

structure Result where
  data : List Answer
  cost : ℕ

def readAnswer (H : Heap) (a : ℕ) : Answer :=
  let flag := valB H (first H a)
  let p := second H a
  (flag,valN H (first H p),valN H (second H p))

/-- A tag and two indices are written for each target. A well formed list
always follows a backward link. The malformed arm is unreachable. -/
def readList (H : Heap) (p : ℕ) : Result :=
  match H.mem p with
  | .pair a q =>
    if _h : q < p then
      let rest := readList H q
      ⟨readAnswer H a :: rest.data,16+rest.cost⟩
    else ⟨[],1⟩
  | _ => ⟨[],1⟩
termination_by p

def answers (o : Phys.Out) : Result := readList o.heap o.ptr

variable {M p : ℕ} {H : Heap}

theorem readAnswer_ok {a : Answer} (ha : At H p (pack a)) : readAnswer H p = a := by
  change At H p (.pair (.flag a.1) (.pair (.nat a.2.1) (.nat a.2.2))) at ha
  have h := second_at ha
  simp [readAnswer,val_bool (first_at ha),val_nat (first_at h),val_nat (second_at h)]

theorem readList_ok {xs : List Answer} (s : Sound M H) (h : At H p (pack xs)) :
    (readList H p).data=xs ∧ (readList H p).cost=16*xs.length+1 := by
  induction xs generalizing p with
  | nil =>
    change At H p .nil at h
    cases h with
    | nil _ eq => rw [readList]; simp [eq]
  | cons x xs ih =>
    change At H p (.pair (pack x) (pack xs)) at h
    cases h with
    | pair hp eq hx ht =>
      rename_i i j
      have legal := s _ hp
      rw [eq] at legal
      have hj : j < p := legal.2
      obtain ⟨hx',hc⟩ := ih ht
      rw [readList]
      simp only [eq,dite_eq_left hj,readAnswer_ok hx,hx',hc,List.length_cons,true_and]
      omega

theorem read_ok {n w : ℕ} {o : Phys.Out} {xs : List Answer}
    (h : Schedule.Finished n w o xs) :
    (answers o).data=xs ∧ (answers o).cost=16*xs.length+1 :=
  readList_ok h.2.1 h.1

theorem clock (o : Phys.Out) {n w : ℕ} {xs : List Answer}
    (h : Schedule.Finished n w o xs) (e : xs.length ≤ n) :
    (answers o).cost ≤ 16*(n+1) := by
  rw [(read_ok h).2]; omega

end RealT4.Print
