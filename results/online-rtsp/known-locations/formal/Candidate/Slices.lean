import Candidate.Witness
namespace OnlineRTSP.Deterministic

theorem books_join {r s : List Request} {xs ys : Delivery}
    (a : booksValid r xs = true) (b : booksValid s ys = true) :
    booksValid (r++s) (xs++ys) = true := by
  induction r generalizing xs with
  | nil =>
    cases xs with
    | nil => exact b
    | cons => contradiction
  | cons x l ih =>
    cases xs with
    | nil => contradiction
    | cons u us =>
      rw [booksValid,Bool.and_eq_true] at a
      simp only [List.cons_append,booksValid,Bool.and_eq_true]
      exact ⟨a.1,ih a.2⟩

theorem slice_join (r : List Request) (i n : Nat) {xs ys : Delivery}
    (a : booksValid ((r.drop i).take n) xs = true)
    (b : booksValid (r.drop (i+n)) ys = true) :
    booksValid (r.drop i) (xs++ys) = true := by
  have h : booksValid ((r.drop i).drop n) ys = true := by rw [List.drop_drop];exact b
  have q := books_join a h
  rwa [List.take_append_drop] at q

end OnlineRTSP.Deterministic
