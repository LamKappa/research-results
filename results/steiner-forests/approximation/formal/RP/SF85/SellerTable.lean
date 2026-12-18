import RP.SF85.Sellers
namespace Rates
open Finset
variable {I X : Type} [DecidableEq I] {m : Desk I} {b₀ : Server I X} {L : List I}

namespace Desk
def read : List (I × ℚ) → I → ℚ
 | [],_ => 0
 | (j,a)::xs,i => if i=j then a else read xs i

def pack (L : List I) (s : I → ℚ) := L.map (fun i => (i,s i))

theorem lookup {i : I} {L : List I} (hi : i ∈ L) (s : I → ℚ) :
    read (pack L s) i = s i := by
  induction L with
  | nil => cases hi
  | cons j L ih =>
    simp only [pack,List.map_cons,read]
    by_cases h : i=j
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

structure Buffer (I X : Type) where
  seen : ℕ
  tab : List (I × ℚ)
  bought : List (Trade I X)

def Buffer.expand (b : Buffer I X) : Track I X :=
  ⟨b.seen,read b.tab,b.bought⟩

def Buffer.store (L : List I) (st : Track I X) : Buffer I X :=
  ⟨st.seen,pack L st.current,st.bought⟩

def agrees (m : Desk I) (b : Buffer I X) (st : Track I X) :=
  b.seen = st.seen ∧ b.bought = st.bought ∧
  ∀ i ∈ m.keys,read b.tab i=st.current i

variable {b : Buffer I X} {st : Track I X} (hl : ∀ i ∈ m.keys, i ∈ L)

include hl
theorem equal_act (b₀ : Server I X) (hb : agrees m b st) :
    agrees m (Buffer.store L (m.act (m.update b₀) b.expand)) (m.act (m.update b₀) st) := by
  obtain ⟨hs,hw,hv⟩ := hb
  have he : m.publicAt b.expand.current=m.publicAt st.current := by
    funext i
    unfold publicAt
    split
    next hi => exact hv _ hi
    rfl
  have hh : m.update b₀ b.expand.current=m.update b₀ st.current := congrArg (m.request b₀) he
  unfold act
  rw [hh]
  cases m.update b₀ st.current with
  | increase v =>
    refine ⟨congrArg (·+1) hs,hw,?_⟩
    intro i hi
    change read (pack L (m.grow (read b.tab) v)) i = m.grow st.current v i
    rw [lookup (hl _ hi),grow,grow,hv _ hi]
  | decrease r =>
    refine ⟨hs,congrArg (List.cons r) hw,?_⟩
    intro i hi
    change read (pack L (m.lower (read b.tab) r)) i = m.lower st.current r i
    rw [lookup (hl _ hi),lower,lower,hv _ hi]
end Desk
namespace Desk
def next (m : Desk I) (g : Rule I X) (L : List I) (b : Buffer I X) :=
  if b.seen < m.rounds then Buffer.store L (m.act g b.expand) else b

def loop (m : Desk I) (g : Rule I X) (L : List I) : ℕ → Buffer I X → Buffer I X
  | 0,b => b
  | n+1,b =>
      if b.seen < m.rounds then loop m g L n (Buffer.store L (m.act g b.expand))
      else b

theorem loop_idle (m : Desk I) (g : Rule I X) (L : List I)
    {b : Buffer I X} (he : ¬ b.seen < m.rounds) (n : ℕ) : m.loop g L n b = b := by
  cases n <;> simp [loop,he]

theorem loop_serial (m : Desk I) (g : Rule I X) (L : List I)
    (b : Buffer I X) (n : ℕ) : m.loop g L (n+1) b = m.loop g L n (m.next g L b) := by
  by_cases h : b.seen < m.rounds
  · rw [loop,ite_eq_left h,next,ite_eq_left h]
  · rw [loop_idle _ _ _ h,next,ite_eq_right h,loop_idle _ _ _ h]

variable (hl : ∀ i ∈ m.keys, i ∈ L)

include hl
theorem aligned {b : Buffer I X} {a : ℕ}
    (h : agrees m b (m.run (m.update b₀) a)) (n : ℕ) :
    agrees m (m.loop (m.update b₀) L n b) (m.run (m.update b₀) (a+n)) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [loop_serial,show a+(n+1)=a+1+n by omega]
    apply ih
    rw [next,run]
    rw [h.1]
    split
    · exact equal_act hl b₀ h
    · exact h

omit hl in
def init (I X : Type) : Buffer I X := ⟨0,[],[]⟩

theorem reads (n : ℕ) :
    agrees m (m.loop (m.update b₀) L n (init I X)) (m.run (m.update b₀) n) := by
  have h₀ : agrees m (init I X) (m.run (m.update b₀) 0) := ⟨rfl,rfl,fun _ _ => rfl⟩
  simpa only [zero_add] using aligned hl h₀ n


def fast (m : Desk I) (t : Server I X) (L : List I) :=
  (m.loop (m.update t) L m.fuel (init I X)).bought

theorem same (b₀ : Server I X) : m.fast b₀ L = m.result b₀ :=
  (reads (b₀:=b₀) hl m.fuel).2.1

end Desk
end Rates
