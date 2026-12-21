import Word3.LinkAccess

/-! Save and restore the rank search registers around the real RAM
subroutine. The input slot 6 selects the candidate ordinal. Scratch
arithmetic and the score are never read from the proof parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}

def save := [(34,5),(35,6),(36,7),(37,8),(14,6),(0,24)]
def restore := [(5,34),(6,35),(7,36),(8,37),(0,17)]
def wrap (body : Ram.Code) :=
  Ram.Code.seq (Link.moves save) (.seq body (Link.moves restore))

def Frame (x : Task p m W) (m n : Store) :=
  Rank.Partition.preserve m n ∧ ∀ i, x.J.static i → n i=m i

theorem before_call
    (hy : Permanent b x y) (h6 : y 6=x.j) :
    Host.point x.J.tmp q D (ctx b W) x (Link.moved y save) ∧
      Link.moved y save 0=x.J.tmp ∧
      Link.moved y save 34=y 5 ∧ Link.moved y save 35=y 6 ∧
      Link.moved y save 36=y 7 ∧ Link.moved y save 37=y 8 ∧
      ∀ i, x.J.static i → Link.moved y save i=y i := by
  have he := x.areas
  have h24 := hy.1.fixed.directory.scratch
  have keep (i : ℕ) (hi : x.J.static i) : Link.moved y save i=y i := by
    unfold Job.static at hi
    apply moved_outside
    intro s hs
    simp only [save,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  refine ⟨⟨?_,?_,y,hy,?_⟩,?_,?_,?_,?_,?_,keep⟩
  · change x.J.tmp ≤ x.J.tmp-9+9
    omega
  · change Link.moved y save 14=x.j
    simp [Link.moved,save,Ram.set,h6]
  · intro i hi
    change Link.moved y save (9+(i-9))=_
    rw [Nat.add_sub_of_le (x.bounds hi).1]
    exact keep i hi
  all_goals simp [save,Link.moved,Ram.set,h24]

theorem after_call {u : Store} (h : Host.quiet x.J.tmp q (Link.moved y save) u)
    (before : ∀ i, x.J.static i → Link.moved y save i=y i) :
    Frame x y (Link.moved u restore) := by
  have := x.areas
  have ctrl (i : ℕ) (hi : 34 ≤ i) (ht : i ≤ 37) : u i=Link.moved y save i :=
    h _ (by omega) (.inr (by omega)) (.inl (by omega))
  have k (i : ℕ) (hi : 9 ≤ i) : Link.moved u restore i=u i := by
    apply moved_outside
    intro s hs
    simp only [restore,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  constructor
  · intro i hi ht
    by_cases he : 9 ≤ i
    · rw [k _ he,h _ he (.inl (by omega)) (.inl (by omega))]
      simp [save,Link.moved,Ram.set,show i≠34 by omega,show i≠35 by omega,
        show i≠36 by omega,show i≠37 by omega,show i≠14 by omega,show i≠0 by omega]
    · have h34 := ctrl 34 le_rfl (by decide)
      have h35 := ctrl 35 (by decide) (by decide)
      have h36 := ctrl 36 (by decide) (by decide)
      have h37 := ctrl 37 (by decide) le_rfl
      simp [save,Link.moved,Ram.set] at h34 h35 h36 h37
      have choices : i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases choices with rfl|rfl|rfl|rfl <;>
        simp [restore,Link.moved,Ram.set,h34,h35,h36,h37]
  · intro i hi
    have bounds := x.bounds hi
    exact (k _ bounds.1).trans ((h _ bounds.1 (.inr (by unfold Job.static at hi;omega))
      (.inl bounds.2)).trans (before i hi))

end Task
end Word3.Probe.Link.Launch
