import RP.Tempo.Stacks
namespace Tempo.Stack
open Port

/-- Static renaming on syntax. No new run instruction is needed. -/
inductive Perm | top | aux

def Perm.on : Perm → Port → Port
 | .top,data => temp
 | .top,temp => data
 | .aux,temp => todo
 | .aux,todo => temp
 | _,i => i

def Perm.fix (p : Perm) (s : Store) : Store :=
  match p with
  | .top => ⟨s.b,s.a,s.p,s.t,s.u⟩
  | .aux => ⟨s.a,s.p,s.b,s.t,s.u⟩

def perm (w : Perm) : Cmd → Cmd
 | .skip => .skip
 | .push i b => .push (w.on i) b
 | .pop i => .pop (w.on i)
 | .seq p q => perm w p ⨟ perm w q
 | .branch i g p q => .branch (w.on i) g (perm w p) (perm w q)
 | .loop i g p => .loop (w.on i) g (perm w p)

theorem perm_read (w : Perm) (i : Port) (s : Store) :
    (w.fix s).read (w.on i)=s.read i := by cases w <;> cases i <;> rfl

theorem perm_push (w : Perm) (i : Port) (b : Bool) (s : Store) :
    w.fix (s.push i b)=(w.fix s).push (w.on i) b := by cases w <;> cases i <;> rfl

theorem perm_pop (w : Perm) (i : Port) (s : Store) :
    w.fix (s.pop i)=(w.fix s).pop (w.on i) := by cases w <;> cases i <;> rfl

theorem Run.rename {p s t n} (w : Perm) (h : Run p s t n) :
    Run (perm w p) (w.fix s) (w.fix t) n := by
  induction h with
  | skip s => exact Run.skip _
  | push s i b => rw [perm,perm_push];exact Run.push ..
  | pop s i => rw [perm,perm_pop];exact Run.pop ..
  | seq _ _ ih ig => exact Run.seq ih ig
  | yes he _ ih => exact Run.yes (by rw [perm_read];exact he) ih
  | no he _ ih => exact Run.no (by rw [perm_read];exact he) ih
  | halt he => exact Run.halt (by rw [perm_read];exact he)
  | again he _ _ ih ig => exact Run.again (by rw [perm_read];exact he) ih ig
theorem Does.rename {p s t n} (h : Does p s t n) (w : Perm) :
    Does (perm w p) (w.fix s) (w.fix t) n :=
  let ⟨_,h1,h2⟩ := h
  ⟨_,h1.rename w,h2⟩

/-- Prefix of a top-controlled loop, possibly with more iterations to go. -/
def Prefix (i : Port) (g : Test) (p : Cmd) (s t : Store) (n : ℕ) :=
  ∀ ⦃u : Store⦄ ⦃m : ℕ⦄, Does (.loop i g p) t u m → Does (.loop i g p) s u (n+m)
namespace Prefix
variable {p : Cmd} {i : Port} {g : Test} {s t u : Store} {m n : ℕ}
theorem one (he : sees g (s.read i)=true) (h : Does p s t m) :
    Prefix i g p s t (1+m) := fun ⦃_ _⦄ b => h.yesLoop b he
theorem more (h : Prefix i g p s t n) (hn : n≤m) : Prefix i g p s t m :=
  fun ⦃_ _⦄ b => (h b).enlarge (Nat.add_le_add_right hn _)
theorem next (h : Prefix i g p s t n) (k : Prefix i g p t u m) :
    Prefix i g p s u (n+m) := fun ⦃_ _⦄ b => (h (k b)).enlarge (Nat.add_assoc ..).ge
theorem finish (h : Prefix i g p s t m) (he : sees g (t.read i)=false) :
    Does (.loop i g p) s t (m+1) := h (Does.byTime (.halt he))
end Prefix
end Tempo.Stack
