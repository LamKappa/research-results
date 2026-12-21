import Word3.ShiftOpen

/-! Populate a matrix of conditional choices from two lengths and a
base pointer. The array is overwritten in reverse row-major order and
requires no zero-initialization. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}
variable {G : Type} [Fintype G] (D : Design G k)

theorem construct (hm : Width C M) (hn : Width C N)
    (hb : NatFast C baseAt) (free : Fill.Free C baseAt (fun x => M x * N x)) :
    Does C (fun x => M x * N x * (2^N x+1))
      (Fill.Done C baseAt (N:=fun x => M x * N x) (fun x => payload D (M x) (N x))) := by
  let h := hm.read.mul hn.read
  let item := fun x => payload D (M x) (N x)
  let t := Fill.tour free item
  have e := Fill.inside free item
  have hi := t.index h.word
  have hs := hi.add (NatFast.const t.stage 1)
  have block := e.nat hb
  have rows := hm.pull e
  have cols := hn.pull e
  have hr : Access t.stage (M:=fun j => M j.1.1) (N:=fun j => N j.1.1)
      (fun j => scan D (M j.1.1) (N j.1.1) (j.1.2.val+1)) := by
    apply partial_access D cols.read hs block (fun x => x.1.2.isLt)
    intro j dev mem h₀
    exact ⟨j.1.2.isLt,(free.place h₀.1.data).2,h₀.1.written⟩
  have selected := pick_read D (i:=fun j => j.1.2) rows cols hr hi
  apply Fill.generate (L:=fun x => 2^N x) free hb h
  exact Linear.change selected (fun j => (current D j.1.2).symm)

theorem write_matrix (hm : Width C M) (hn : Width C N)
    (hb : NatFast C baseAt) (free : Fill.Free C baseAt (fun x => M x * N x)) :
    Does C (fun x => M x * N x * (2^N x+1))
      (fun x dev m u => C.ready x dev u ∧
        Fill.Frame C baseAt (fun x => M x * N x) x m u ∧
        Stored u (baseAt x) (scan D (M x) (N x) 0)) := by
  apply (construct D hm hn hb free).imp
  rintro x dev m u _ ⟨h,f,table⟩
  refine ⟨h,f,?_⟩
  intro i j
  have eq := (table (address i j)).trans (direct_payload D i j)
  rwa [address_eq,←add_assoc] at eq

end Word3.Schedule
