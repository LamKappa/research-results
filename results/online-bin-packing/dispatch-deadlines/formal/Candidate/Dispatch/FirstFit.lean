import Candidate.Dispatch.Realize

/-! On a waiting schedule, the actual leave time is the minimum
deadline. The physical oldest-first scan is then exactly FirstStep. -/
noncomputable section
namespace OBP.Dispatch
variable {η : ℝ} {x : Item} {xs : List Item} {s : Schedule}

theorem eligible_iff {b : Trip} (safe : Safe b)
    (due : ∃ y ∈ b.goods, b.time = y.d) : Eligible x b ↔ Can b.goods x := by
  obtain ⟨y,hy,eq⟩ := due
  exact ⟨fun h => ⟨h.2,fun z hz => h.1.trans (safe.2 z hz).2⟩,
    fun h => ⟨(h.2 y hy).trans eq.ge,h.1⟩⟩

open Classical in
private def search (x : Item) : List Bin → List Bin
  | [] => [{x}]
  | b :: l => if Can b x then (x ::ₘ b) :: l else b :: search x l

private theorem scan_eq (h : ∀ b ∈ s, Safe b) (d : Due s) :
    scan x s = search x (loads s) := by
  classical
  induction s with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨db,dl⟩ := List.forall_mem_cons.mp d
    change scan x (b :: l) = search x (b.goods :: loads l)
    rw [scan,search,eligible_iff hb db,ih hl dl]

private theorem skip (a b : List Bin) (h : ∀ z ∈ a, ¬ Can z x) :
    search x (a++b) = a ++ search x b := by
  classical
  induction a with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append,search,ite_eq_right hy,ih hs,List.cons_append]

private theorem first_search {a b} (step : FirstStep x a b) :
    b.reverse = search x a.reverse := by
  classical
  cases step with
  | fresh _ h =>
    have he := skip a.reverse [] (x:=x) (fun z hz => h z (List.mem_reverse.mp hz))
    simpa [search] using he.symm
  | reuse p b q fit no =>
    have he := skip q.reverse (b :: p.reverse) (x:=x)
      (fun z hz => no z (List.mem_reverse.mp hz))
    simpa [search,fit] using he.symm

theorem scan_correct {q : List Bin} (h : ∀ b ∈ s, Safe b) (d : Due s) :
    FirstStep x (records s) q ↔ q.reverse = scan x s := by
  rw [scan_eq h d]
  constructor
  · intro st
    simpa [records] using first_search st
  · intro he
    obtain ⟨l,hl⟩ := FF.next_exists x (records s)
    have eq : l.reverse = q.reverse := by simpa [records,he] using first_search hl
    exact List.reverse_injective eq ▸ hl

theorem Agrees.first {A : Rule η} {P : Param.Policy η} (e : Agrees A P)
    (hd : ∀ xs h, Due (A.plan xs h)) : A.First ↔ P.First := by
  have step (x : Item) (xs : List Item) (h : Param.Input η (x :: xs)) :
      FirstStep x (P.run xs) (P.run (x::xs)) ↔
      loads (A.plan (x::xs) h) = scan x (A.plan xs (prior h)) := by
    rw [← e xs (prior h),scan_correct (fun b hb => ((A.valid xs (prior h)).2 b hb).2) (hd _ _),
      ← e (x::xs) h,records,List.reverse_reverse]
  exact ⟨fun f x l h => (step x l h).mpr (f.2 x l h),
    fun f => ⟨hd,fun x l h => (step x l h).mp (f x l h)⟩⟩

theorem Rule.first_erase {A : Rule η} (h : A.First) : A.erase.First :=
  (A.erase_agrees.first h.1).mp h

def firstFit (η : ℝ) : Rule η := Realize.waiting (Param.restrict OBP.firstFit η)

theorem firstFit_ok (η : ℝ) : (firstFit η).First :=
  ((Realize.agrees _).first (fun _ h => Realize.due _ h)).mpr (Param.restrict_first η)

theorem firstFit_run (h : Param.Input η xs) :
    records ((firstFit η).plan xs h) = OBP.firstFit.run xs := wait_records _

end OBP.Dispatch
