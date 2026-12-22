import RP.Tempo.Series

/-! An actual input word carries the row IDs and each labelled column
with its incidence set. Identical supports retain different column IDs. -/
namespace Tempo
open QCode Tickets Finset
namespace Matrix

section
variable {α β : Type} [QCode α] [QCode β] [DecidableEq α] [DecidableEq β] [Fintype β]
def columns (C : Finset α) (r : α → R67.Mask β) :=
  (univ : Finset β).image (fun b => (b, col C r b))
def names (C : Finset α) (r : α → R67.Mask β) := word (C,columns C r)

omit [QCode α] [QCode β] in
theorem exact_col (C : Finset α) (r : α → R67.Mask β) (b : β) :
    ((columns C r).filter (fun z => z.1=b)).biUnion Prod.snd=col C r b := by
  ext i
  simp [columns]

omit [QCode α] [QCode β] in
theorem all_cols (C : Finset α) (r : α → R67.Mask β) :
    (columns C r).image Prod.fst=univ := by
  rw [columns,image_image]
  exact image_id

def complete (C : Finset α) (r : α → R67.Mask β) (k d : ℕ) :=
  (Tickets.fast C r k d).map (showOne univ (col C r))

theorem readable (C : Finset α) (r : α → R67.Mask β) (k d : ℕ) :
    complete C r k d = (menu C r k d).map (fun z =>
      z.kept.image fun i => (i,named C r z i)) := by
  rw [complete,fast_equal]
  rfl
end

section
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (B i)]
    {m : Scale} {x : I → Word} {C : ∀ i, Finset (A i)}
    {r : ∀ i,A i → R67.Mask (B i)}

theorem read_column (h : Ready m x (fun i => columns (C i) (r i))) :
    CanCall m x (fun i => col (C i) (r i)) := by
  intro J j y u a ha
  have ht := (h.via u).keep (fun i z => z.1=a i) fun v _ hz _ =>
    hz.proj1.eq (ha.via v)
  exact (ht.biUnion (fun _ => Prod.snd) (fun _ _ hz _ => hz.proj2)).change
    fun _ => exact_col ..

theorem read_all (h : Ready m x (fun i => columns (C i) (r i))) :
    Ready m x (fun i => (univ : Finset (B i))) :=
  (h.image (fun _ => Prod.fst) (fun _ _ hz _ => hz.proj1)).change fun _ => all_cols ..

theorem display (m : Scale) (C : ∀ i, Finset (A i)) (r : ∀ i,A i → R67.Mask (B i)) (k d : ℕ) :
    Ready m (fun i => names (C i) (r i)) (fun i => complete (C i) (r i) k d) := by
  have h := Ready.start m (fun i => (C i,columns (C i) (r i)))
  exact h.proj1.series (read_all h.proj2) (read_column h.proj2) k d
end

structure Input where
  n : ℕ
  d : ℕ
  entry : Fin n → R67.Mask (Fin d)

namespace Input
def rows (a : Input) : Finset (Fin a.n) := univ
def supply (a : Input) := names a.rows a.entry
def result (k d : ℕ) (a : Input) := complete a.rows a.entry k d

theorem run (m : Scale) (k d : ℕ) :
    ∃ p : Program, ∃ e : ℕ, ∀ a : Input,
        (p.run m a.supply).1 = word (result k d a) ∧
        (p.run m a.supply).2 ≤ (m.size a.supply + 2)^e :=
  (display m Input.rows Input.entry k d).use.spec

end Input
end Matrix
end Tempo
