import Candidate.Offline2087.AuditRoute
import Candidate.Offline2087.Multiplicity
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

section
variable {C V : Type} (f : Field C V)
def product {A B : Type} (xs : List A) (ys : List B) :=
  xs.flatMap fun x => ys.map (Prod.mk x)
def supplies := product f.labels (Network.complete f.vs)
def tags := product f.labels f.vs
def capacity := (supplies f).length*2
def range (u : Nat) := List.range (capacity f*u+1)
structure Grid (u M : Nat) : Prop extends Regular f where
  bands : f.labels.length≤M
  integral : ∀ e, ∃ k : Nat, k≤u ∧ fare f.d e=(k:Rat)
  positive : ∀ e, fare f.d e=0 → e.1=e.2
  seeded : Nonempty C

variable [DecidableEq C]
def prices (g : Routes C V) := f.labels.map (fun i => (suffix f g i).floor.toNat)
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {N M : Nat}

theorem pair_mem {A B : Type} {l : List A} {r : List B} {e : A × B} :
    e∈product l r ↔ e.1∈l ∧ e.2∈r := by
  rcases e with ⟨a,b⟩;simp only [product,List.mem_flatMap,List.mem_map,Prod.mk.injEq];grind

omit [DecidableEq C] [DecidableEq V] in
theorem Regular.edge (a : Regular f) (e : C × Edge V) : e∈supplies f :=
  pair_mem.mpr ⟨a.colors _,in_complete.mpr ⟨a.pts _,a.pts _⟩⟩
omit [DecidableEq C] [DecidableEq V] in
theorem Regular.marker (a : Regular f) (r : C × V) : r∈tags f := pair_mem.mpr ⟨a.colors _,a.pts _⟩

theorem Regular.shorten (a : Regular f) (g : Routes C V) :
    (trim g).length ≤ capacity f := trimmed_length g _ a.edge

theorem exact_sum {A : Type} (l : List A) (v : A → Rat) (u : Nat)
    (p : ∀ a∈l, ∃ n : Nat, n≤u ∧ v a=(n:Rat)) :
    ∃ k : Nat, k≤l.length*u ∧ sumOn l v=(k:Rat) := by
  induction l with
  | nil => exact ⟨0,Nat.zero_le _,show (0:Rat)=(↑(0:Nat):Rat) by decide⟩
  | cons a l ih =>
    obtain ⟨j,q,h⟩ := p a (.head _)
    obtain ⟨k,r,w⟩ := ih (fun _ m => p _ (.tail _ m))
    refine ⟨j+k,by rw [List.length_cons,Nat.succ_mul];omega,?_⟩
    change v a + sumOn l v=_
    rw [h,w,Rat.natCast_add]

theorem count_cast (n : Nat) : (n:Rat).floor.toNat=n := by
  rw [←Rat.intCast_natCast,Rat.floor_intCast,Int.toNat_natCast]

omit [DecidableEq V] in
theorem Grid.steps (t : Grid f N M) (g : Routes C V) (i : C) :
    let k := (suffix f g i).floor.toNat
    k ≤ g.length*N ∧ suffix f g i=(k:Rat) := by
  obtain ⟨k,n,z⟩ := exact_sum g
    (fun v => if rank f i≤rank f v.1 then fare f.d v.2 else 0) N (by
      intro v _
      split
      · exact t.integral _
      · exact ⟨0,Nat.zero_le _,by decide⟩)
  change suffix f g i=(k:Rat) at z
  dsimp only;rw [z,count_cast];exact ⟨n,rfl⟩

omit [DecidableEq C] [DecidableEq V] in
theorem Grid.total (t : Grid f N M) (g : Routes C V) :
    ∃ k : Nat, k≤g.length*N ∧ Blocks.total f g=(k:Rat) :=
  exact_sum g _ N (fun _ _ => t.integral _)

omit [DecidableEq V] in
theorem Grid.present (t : Grid f N M) (k : g.length≤capacity f) :
    prices f g ∈ choices (range f N) M := by
  apply choices_iff.mpr
  refine ⟨?_,by rw [prices,List.length_map];exact t.bands⟩
  intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_trans (t.steps g i).1 (Nat.mul_le_mul_right _ k)))

omit [DecidableEq V] in
theorem Grid.priced (t : Grid f N M) (eq : prices f g=prices f h) (i : C) :
    suffix f g i=suffix f h i := by
  rw [(t.steps g i).2,(t.steps h i).2]
  exact congrArg NatCast.natCast (mapped eq (t.colors i))

end Offline2087.Blocks
