import Word3.Span

/-! A uniform implementation of array generation and an indexed
conditional sweep. No information about earlier writes is assumed
beyond the exact suffix that this run has produced. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}

theorem Does.imp_room {P Q : Goal X} (h : Does C L P)
    (f : ∀ {x D m y}, C.ready x D m → C.first ≤ C.fence x → P x D m y → Q x D m y) :
    Does C L Q := by
  obtain ⟨code,s,w,k,run⟩ := h
  refine ⟨code,s+C.first,w,k,?_⟩
  intro x D m r
  have u : C.first ≤ C.fence x := (Nat.le_add_left ..).trans r.room
  exact (run (r.weaken (Nat.le_add_right ..) le_rfl)).imp fun _ h => f r.data u h

namespace Fill
variable {B : X → ℕ} {f : (x : X) → Fin (N x) → ℤ}

def Done (C : Context X) (B : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) : Goal X :=
  fun x D m u => C.ready x D u ∧ Frame C B N x m u ∧ Installed u (B x) (f x)

theorem generate (free : Free C B N) (hb : NatFast C B) (hn : NatFast C N)
    (value : Linear (tour free f).stage (fun j => L j.1.1) (fun j => f j.1.1 j.1.2)) :
    Does C (fun x => N x * (L x+1)) (Done C B f) := by
  have hd := inside free f
  have atWord := (hd.nat hb).add ((tour free f).index hn.word)
  have r := Does.write atWord value (fun h => location free f h)
  have run : Does (tour free f).stage (fun j => L j.1.1) (tour free f).next := by
    apply r.imp_room
    intro j D m y h room v
    exact advance free h v (room.trans (free.place h.1.data).1)
  apply ((tour free f).fixed (L:=L) hn run).imp
  intro x D m y _ h
  exact ⟨h.data,h.frame,fun i => h.written i (Nat.zero_le _)⟩

def Local (C : Context X) (N : X → ℕ) (f : (x : X) → Fin (N x) → ℤ) : Prop :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Fast E (fun y => f (π y) (j y))

theorem start (free : Free C B N) (hb : NatFast C B) (hn : NatFast C N)
    (value : Local C N f) : Does C N (Done C B f) := by
  have u := value (inside free f) (fun j => j.1.2) ((tour free f).index hn.word)
  have h := generate (L:=fun _ => 0) free hb hn (u.linear _)
  exact h.widen fun x => by simp

end Fill
end Word3.Ram
