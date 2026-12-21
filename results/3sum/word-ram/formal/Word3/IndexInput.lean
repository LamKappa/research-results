import Word3.Pairs

/-! Foundational arrays shared by value dictionaries and inverse
projection dictionaries. -/
set_option autoImplicit false
namespace Word3.Trie.Model
open Ram Batch
variable {X : Type} {C : Context X} {B d s N : X → ℕ}
  {K : X → ℕ → ℕ} {V : X → ℕ → ℤ} {mode : Bool} {w : ℕ}

def payload (mode : Bool) (V : ℕ → ℤ) : ℕ → ℤ :=
  if mode then V else fun i => (i:ℤ)+1

def actual (mode : Bool) (N : ℕ) (K : ℕ → ℕ) (V : ℕ → ℤ) :=
  if mode then amount N K V 0 else earliest N K 0

def controls (B d s N : X → ℕ) :=
  [Stamp.reg 0 B,Stamp.reg 6 N,Stamp.reg 7 s,Stamp.reg 16 d]

theorem header (r : Reserved C 17) (hb : NatFast C B) (hd : Width C d)
    (hs : NatFast C s) (hn : NatFast C N) :
    Does C (fun _ => 0) (Stamp.Put C (controls B d s N)) := by
  apply Stamp.run
  · intro z hz
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact r.legal (by decide : 0<17) hb
    · exact r.legal (by decide : 6<17) hn
    · exact r.legal (by decide : 7<17) hs
    · exact r.legal (by decide : 16<17) hd.read
  · intro x
    simp [controls,Stamp.reg,Stamp.atNat]

structure Setup (C : Context X) (B d s N : X → ℕ) : Prop where
  reserved : Reserved C 17
  base : NatFast C B
  depth : Width C d
  src : NatFast C s
  count : NatFast C N
  live : Fill.Free C s (fun x => 2*N x)
  above : ∀ x, 17 ≤ s x
  separate : ∀ x, s x + 2*N x ≤ B x
  space : ∀ {x D m}, C.ready x D m → past (B x) (1+N x*d x) ≤ D.words

structure Data (C : Context X) (mode : Bool) (d N : X → ℕ)
    (K : X → ℕ → ℕ) (V : X → ℕ → ℤ) (w : ℕ) : Prop where
  items : Pairs.Local C N K (fun x => payload mode (V x))
  keys : ∀ x i, i < N x → K x i < 2^d x
  magnitudes : ∀ x i, i < N x → (payload mode (V x) i).natAbs ≤ (C.n x+2)^w

def Unchanged (C : Context X) (s stop : X → ℕ) (x : X) (m u : Store) :=
  ∀ j ≥ 17, j < C.first ∨ C.fence x ≤ j → j < s x ∨ stop x ≤ j → u j = m j

structure Prepared (C : Context X) (B d s N : X → ℕ)
    (K : X → ℕ → ℕ) (W : X → ℕ → ℤ) (x : X) (D : Device) (m u : Store) : Prop where
  live : C.ready x D u
  header : ∀ r ∈ controls B d s N, u (r.place x) = r.data x
  records : Installed u (s x) (N x) (K x) (W x)
  same : Unchanged C s (fun x => s x+2*N x) x m u

theorem prepare (h : Setup C B d s N) (a : Data C mode d N K V w) :
    Does C (fun x => 2*N x) (Prepared C B d s N K (fun x => payload mode (V x))) := by
  have z := Pairs.write (K:=K) (V:=fun x => payload mode (V x)) h.live h.src h.count a.items
  have g := header h.reserved h.base h.depth h.src h.count
  apply Does.seq z g (fun _ => rfl) (fun _ => rfl) (fun _ t => t.1)
  intro x D m y u _ t r
  have keep (i : ℕ) (hi : 17 ≤ i) (he : i < C.first ∨ C.fence x ≤ i) : u i = y i := by
    apply r.frame _ he
    intro z hz
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [Stamp.reg,Stamp.atNat] <;> omega
  refine ⟨r.ready,r.cells,?_,fun j hj e l => (keep _ hj e).trans (t.2.1 j e l)⟩
  intro j hj
  have := (h.live.place t.1).1
  have lo := h.above x
  exact ⟨(keep _ (by omega) (.inr (by omega))).trans (t.2.2 j hj).1,
    (keep _ (by omega) (.inr (by omega))).trans (t.2.2 j hj).2⟩

end Word3.Trie.Model
