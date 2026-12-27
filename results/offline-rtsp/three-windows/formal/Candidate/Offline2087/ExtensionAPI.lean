import Candidate.Offline2087.Sort

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution
variable {V A : Type} [DecidableEq V]

def sequence (vs : List V) (o : V) (h : V → Rat) := sorted h (vs.erase o)
def extend (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) :=
  build vs o B base h r z (sequence vs o h)

structure Inputs (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) : Prop where
  bank : Valid vs o z r
  norm : normalized base
  home : source B base o=1
  cap : ∀ v, h v ≤ 1
  needs : ∀ v, v≠o → h v ≤ source B base v+r v

variable {vs : List V} {o : V} {B : Roots A V}
    {base : Table A} {h r : V → Rat} {z : Cap V} {D : Nat}
theorem sequence_mem (a : Inputs vs o B base h r z) (x : V) : x ∈ sequence vs o h ↔ x≠o := by
  rw [sequence,(sorted_all ..).2.mem_iff,a.bank.clean.mem_erase_iff]
  exact ⟨And.left,fun e => ⟨e,a.bank.full _⟩⟩

theorem Inputs.ready (a : Inputs vs o B base h r z) :
    Request vs o B base h r z (sequence vs o h) := by
  have k := sorted_all h (vs.erase o)
  refine ⟨a.bank,a.norm,a.cap,k.2.nodup_iff.mpr (a.bank.clean.erase _),
    fun m => (sequence_mem a _).mp m rfl,k.1,?_,?_⟩
  · intro v n;rw [sequence_mem a] at n
    have eq : v=o := by grind
    rw [eq];exact .inl a.home
  · intro v t;exact a.needs _ ((sequence_mem a _).mp t)

theorem Inputs.result (a : Inputs vs o B base h r z) :
    let L := extend vs o B base h r z
    RowsOK B z L ∧ Extends B (seed base) L ∧ ∀ v, h v ≤ covered B L v := by
  obtain ⟨x,y,m⟩ := build_ok a.ready
  refine ⟨x,y,?_⟩
  intro v
  by_cases t : v=o
  · subst v
    have u := hasBase y o
    rw [a.home] at u
    exact Rat.le_trans (a.cap _) u
  · exact m v ((sequence_mem a v).mpr t)

def overhead (vs : List V) := vs.length*((Network.complete vs).length+vs.length)
theorem count (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) :
    (extend vs o B base h r z).length ≤ base.length+overhead vs := by
  apply Nat.le_trans (build_length ..)
  have p : (sequence vs o h).length ≤ vs.length :=
    Nat.le_trans (Nat.le_of_eq (sorted_all ..).2.length_eq) List.erase_sublist.length_le
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ p)

theorem exact_masses (a : Inputs vs o B base h r z)
    (f : fine D base) (q : lattice D z)
    (u : ∀ v, IntegralAt D (r v)) (k : ∀ v, IntegralAt D (h v)) :
    fine D (extend vs o B base h r z) := build_fine a.bank f q u k _ _ a.ready.nonroot

def inventory (vs : List V) (base : Table A) (h r : V → Rat) (z : Cap V) :=
  base.map Prod.snd ++ vs.map h ++ vs.map r ++ (Network.complete vs).map z
def scale (vs : List V) (base : Table A) (h r : V → Rat) (z : Cap V) :=
  Flow.common id (inventory vs base h r z)

omit [DecidableEq V] in
theorem grids (full : ∀ v, v ∈ vs) (base : Table A) (h r : V → Rat) (z : Cap V) :
    let D := scale vs base h r z
    0<D ∧ fine D base ∧ (∀ v, IntegralAt D (h v)) ∧
      (∀ v, IntegralAt D (r v)) ∧ lattice D z := by
  let I := inventory vs base h r z
  have charge (v : Rat) (m : v ∈ I) : IntegralAt (Flow.common id I) v :=
    IntegralAt.common _ _ m
  have cover (u : V) : u ∈ vs := full u
  have e (x : Edge V) : x ∈ Network.complete vs := in_complete.mpr ⟨full _,full _⟩
  refine ⟨Flow.common_positive ..,?_,?_,?_,?_⟩
  · intro t m;apply charge;unfold I inventory
    simp only [List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨_,m,rfl⟩)))
  · intro v;apply charge;unfold I inventory
    simp only [List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,cover v,rfl⟩)))
  · intro v;apply charge;unfold I inventory
    simp only [List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨_,cover v,rfl⟩))
  · intro v;apply charge;unfold I inventory
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e v,rfl⟩)

end Offline2087.Split

namespace Offline2087.Split.Code
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
open Distribution
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {A : I → Type} [ca : ∀ i, Codec (A i)]
    {B : ∀ i, Roots (A i) (V i)}
    {vs : ∀ i, List (V i)} {l : ∀ i, Rows (A i) (V i)}
    {g : ∀ i, Graph (V i)} {z : ∀ i, Cap (V i)}
    {p o : ∀ i, V i} {r : ∀ i, V i → Rat}
    {D : I → Nat} {e : ∀ i, Edge (V i)} {b : I → Rat}
    {base : ∀ i, Distribution.Table (A i)} {target : ∀ i, V i → Rat}

omit dv fv in
theorem grid (pool : Pool n s vs) (data : Calc n s base) (cap : Apply n s z)
    (h : Apply n s target) (d : Apply n s r) :
    Ready n s (fun i => Split.scale (vs i) (base i) (target i) (r i) (z i)) := by
  have b := data.map (fun _ => Prod.snd) (fun a _ => a.snd)
  have x := ((b.append (pool.data.vector h)).append (pool.data.vector d)).append
    (pool.graph.data.vector cap)
  exact x.common (f:=fun _ => id) (fun ⦃_ _⦄ _ _ _ u => u)

theorem extend (pool : Pool n s vs) (home : Calc n s o) (root : RootProgram n s A V B)
    (data : Calc n s base) (cap : Apply n s z) (h : Apply n s target) (d : Apply n s r)
    (good : ∀ i, Inputs (vs i) (o i) (B i) (base i) (target i) (r i) (z i)) :
    Calc n s (fun i => Split.extend (vs i) (o i) (B i) (base i) (target i) (r i) (z i)) := by
  have c := grid pool data cap h d
  have q := fun i => grids (pool.full i) (base i) (target i) (r i) (z i)
  have ord := sort_code (pool.data.erase home) h
  exact build_program pool home root data h d cap ord (fun i => (good i).ready)
    (fun i => (q i).1) c.digits (fun i => (q i).2.2.2.2) (fun i => (q i).2.2.2.1)
    (fun i => (q i).2.2.1) (fun i => (q i).2.1)
end Offline2087.Split.Code
