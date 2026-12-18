import RP.Tempo.TreeCode
/-! Finite programs on five stacks of bits. Push or pop accesses one
bit. A branch looks only at the top bit or emptiness. The counters in
Run count steps of this fixed instruction set, with no unbounded tape
operation included among the instructions. -/
namespace Tempo.Stack
abbrev Tape := List Bool
inductive Port | data | temp | todo | rev | count
open Port
inductive Test | one | busy
structure Store where
  a : Tape
  b : Tape
  p : Tape
  t : Tape
  u : Tape

def state (a b p : Tape) : Store := ⟨a,b,p,[],[]⟩

def Store.read (s : Store) : Port → Tape
 | data => s.a
 | temp => s.b
 | todo => s.p
 | rev => s.t
 | count => s.u

def Store.write (s : Store) (l : Tape) : Port → Store
 | data => {s with a:=l}
 | temp => {s with b:=l}
 | todo => {s with p:=l}
 | rev => {s with t:=l}
 | count => {s with u:=l}

def Store.push (s : Store) (i : Port) (b : Bool) : Store := s.write (b::s.read i) i
def Store.pop (s : Store) (i : Port) : Store := s.write (s.read i).tail i

def sees (g : Test) : Tape → Bool
 | [] => false
 | b::_ => match g with
   | .one => b
   | .busy => true

inductive Cmd
  | skip
  | push (i : Port) (b : Bool)
  | pop (i : Port)
  | seq (p q : Cmd)
  | branch (i : Port) (g : Test) (p q : Cmd)
  | loop (i : Port) (g : Test) (p : Cmd)

infixr:60 " ⨟ " => Cmd.seq

inductive Run : Cmd → Store → Store → ℕ → Prop
  | skip (s) : Run .skip s s 1
  | push (s i b) : Run (.push i b) s (s.push i b) 1
  | pop (s i) : Run (.pop i) s (s.pop i) 1
  | seq {p q s t u n r} : Run p s t n → Run q t u r → Run (p ⨟ q) s u (1+n+r)
  | yes {p q i g s t n} : sees g (s.read i)=true → Run p s t n →
      Run (.branch i g p q) s t (1+n)
  | no {p q i g s t n} : sees g (s.read i)=false → Run q s t n →
      Run (.branch i g p q) s t (1+n)
  | halt {p i g s} : sees g (s.read i)=false → Run (.loop i g p) s s 1
  | again {p i g s t u n r} : sees g (s.read i)=true → Run p s t n →
      Run (.loop i g p) t u r → Run (.loop i g p) s u (1+n+r)

theorem Run.unique {p s a t} (h : Run p s a t) :
    ∀ {b u},Run p s b u → a=b ∧ t=u := by
  induction h with
  | skip | push | pop => intros b u h;cases h;exact ⟨rfl,rfl⟩
  | seq _ _ il ir =>
    intro b u h
    cases h with
    | seq h₁ h₂ =>
      obtain ⟨rfl,rfl⟩ := il h₁
      obtain ⟨rfl,rfl⟩ := ir h₂
      exact ⟨rfl,rfl⟩
  | yes he _ ih =>
    intro b u h
    cases h with
    | yes _ ht => obtain ⟨rfl,rfl⟩ := ih ht;exact ⟨rfl,rfl⟩
    | no h0 _ => simp [he] at h0
  | no he _ ih =>
    intro b u h
    cases h with
    | no _ ht => obtain ⟨rfl,rfl⟩ := ih ht;exact ⟨rfl,rfl⟩
    | yes h0 _ => simp [he] at h0
  | halt he =>
    intro b u h
    cases h with
    | halt _ => exact ⟨rfl,rfl⟩
    | again h0 _ _ => simp [he] at h0
  | again he _ _ il ir =>
    intro b u h
    cases h with
    | halt h0 => simp [he] at h0
    | again _ h₁ h₂ =>
      obtain ⟨rfl,rfl⟩ := il h₁
      obtain ⟨rfl,rfl⟩ := ir h₂
      exact ⟨rfl,rfl⟩

def Does (p : Cmd) (s t : Store) (n : ℕ) := ∃ k,Run p s t k ∧ k≤n
namespace Does
variable {p q : Cmd} {s t u : Store} {m n : ℕ}
theorem byTime (h : Run p s t n) : Does p s t n := ⟨n,h,le_rfl⟩
theorem enlarge (h : Does p s t m) (he : m≤n) : Does p s t n :=
  let ⟨a,b,c⟩ := h
  ⟨a,b,c.trans he⟩
theorem next (h : Does p s t m) (g : Does q t u n) :
    Does (p ⨟ q) s u (1+m+n) := by
  obtain ⟨_,a,h1⟩ := h
  obtain ⟨_,b,h2⟩ := g
  exact ⟨_,.seq a b,by omega⟩
theorem yes {i g} (h : Does p s t n) (he : sees g (s.read i)=true) :
    Does (.branch i g p q) s t (1+n) := by
  obtain ⟨_,a,h1⟩ := h
  exact ⟨_,.yes he a,by omega⟩
theorem no {i g} (h : Does q s t n) (he : sees g (s.read i)=false) :
    Does (.branch i g p q) s t (1+n) := by
  obtain ⟨_,a,h1⟩ := h
  exact ⟨_,.no he a,by omega⟩
theorem yesLoop {i g} (h : Does p s t m) (k : Does (.loop i g p) t u n)
    (he : sees g (s.read i)=true) : Does (.loop i g p) s u (1+m+n) := by
  obtain ⟨_,a,h1⟩ := h
  obtain ⟨_,b,h2⟩ := k
  exact ⟨_,.again he a b,by omega⟩
end Does
end Tempo.Stack
