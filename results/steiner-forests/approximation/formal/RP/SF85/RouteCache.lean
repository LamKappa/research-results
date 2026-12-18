import RP.SF85.RouteRun
namespace R85.Parcel.Dispatch
noncomputable section
open Finset ForestDP
open scoped Classical
variable {V I Γ : Type} [DecidableEq V] [DecidableEq Γ] [QCode V] [QCode Γ] [Fintype V] [DecidableEq I] [Fintype Γ]
    {d : Device V I Γ} {x y z v : V} {l o : List Γ}
    {m n : ℕ} {w : Memory Γ m} {U : Finset (List Γ)}


def least (d : Device V I Γ) (U : Finset (List Γ)) :=
  match U.serial with
  | [] => (∅ : Finset (List Γ))
  | l::r => {argmin d.fee r l}

omit [Fintype V] [Fintype Γ] [DecidableEq I] in
omit [DecidableEq V] [DecidableEq Γ] [QCode V] in
theorem least_one (d : Device V I Γ) (U : Finset (List Γ)) : (least d U).card ≤ 1 := by
  rw [least];split <;> simp

omit [Fintype V] [Fintype Γ] [DecidableEq I] in
omit [DecidableEq V] [DecidableEq Γ] [QCode V] in
theorem least_mem (h : l ∈ least d U) : l ∈ U := by
  rw [least] at h
  split at h
  · contradiction
  next b r he =>
    have hh := mem_singleton.mp h
    rw [← mem_serial,he,hh]
    exact List.mem_cons.mpr (minimum d.fee r b).1

omit [Fintype V] [Fintype Γ] [DecidableEq I] in
omit [DecidableEq V] [DecidableEq Γ] [QCode V] in
theorem least_cost (d : Device V I Γ) (h : l ∈ U) :
    ∃ r ∈ least d U, d.fee r ≤ d.fee l := by
  rw [← mem_serial] at h
  rw [least]
  split
  next he => rw [he] at h;contradiction
  next b r he =>
    rw [he] at h
    refine ⟨_,mem_singleton_self _,?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact (minimum _ _ _).2.1
    exact (minimum _ _ _).2.2 _ h

abbrev State (V Γ : Type) (m : ℕ) := V × V × Memory Γ m
abbrev Registry (V Γ : Type) (m : ℕ) := V → V → Memory Γ m → Finset (List Γ)

def cache (t : Registry V Γ m) : Registry V Γ m :=
  let v := Net.Band.Desk.memo (univ : Finset (State V Γ m)).serial ∅
    (fun i => t i.1 i.2.1 i.2.2)
  fun x y w => v (x,y,w)

theorem cache_eq (t : Registry V Γ m) : cache t=t := by
  funext x y w
  exact Net.Band.Desk.memo_at _ (fun i : State V Γ m => t i.1 i.2.1 i.2.2)
    (mem_serial.mpr (mem_univ _))

instance permit (d : Device V I Γ) (w : Memory Γ m) (i : Γ) :
    Decidable (Accept d.info w i) := by
  unfold Accept
  infer_instance

def idle (x y : V) : Finset (List Γ) := if x=y then {[]} else ∅

omit [DecidableEq Γ] [QCode V] [QCode Γ] [Fintype V] [Fintype Γ] in
theorem idle_eq (x y : V) : idle (Γ:=Γ) x y = Device.vacant x y := by
  by_cases h : x=y <;> simp [idle,Device.vacant,h]

def expand (d : Device V I Γ) (w : Memory Γ m) (x y : V) (t : Registry V Γ m) :=
  idle x y ∪ univ.biUnion fun i =>
    if d.src i=x ∧ Accept d.info w i then
       (t (d.dst i) y (shift d.info i w)).image (List.cons i)
    else ∅

omit [QCode V] [QCode Γ] [Fintype V] in
theorem expand_eq (d : Device V I Γ) (w : Memory Γ m) (x y : V) (t : Registry V Γ m) :
    expand d w x y t = d.offer w x y t := by
  rw [expand,idle_eq,Device.offer]
  ext l
  simp only [mem_union,mem_biUnion]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  by_cases h : d.src i=x ∧ Accept d.info w i <;> simp [h]

abbrev Data (V Γ : Type) (m : ℕ) := List (State V Γ m × Finset (List Γ))

@[noinline] def fill (t : Registry V Γ m) : Data V Γ m :=
  (univ : Finset (State V Γ m)).serial.map fun i => (i,t i.1 i.2.1 i.2.2)

def retrieveAt (data : Data V Γ m) (x y : V) (w : Memory Γ m) :=
  lookup (x,y,w) ∅ data

theorem stored (t : Registry V Γ m) : retrieveAt (fill t)=t :=
  cache_eq t

@[noinline] def layers (d : Device V I Γ) (m : ℕ) : ℕ → Data V Γ m
  | 0 => fill fun x y _ => idle x y
  | n+1 =>
    let values := layers d m n
    let previous := retrieveAt values
    fill fun x y w => least d (expand d w x y previous)

def table (d : Device V I Γ) (m n : ℕ) := retrieveAt (layers d m n)

theorem table_zero (d : Device V I Γ) (m : ℕ) :
    table d m 0 = fun x y _ => idle x y := by
  rw [table,layers,stored]

theorem table_succ (d : Device V I Γ) (m n : ℕ) :
    table d m (n+1) = fun x y w => least d (expand d w x y (table d m n)) := by
  rw [table,layers,stored]
  rfl

theorem table_one (d : Device V I Γ) (w : Memory Γ m) (x y : V) (n : ℕ) :
    (table d m n x y w).card ≤ 1 := by
  cases n with
  | zero => simp only [table_zero,idle];split <;> simp
  | succ n => simp only [table_succ];exact least_one _ _

theorem few_options (d : Device V I Γ) (w : Memory Γ m) (x y : V) (n : ℕ) :
    (d.offer w x y (table d m n)).card ≤ 1 + Fintype.card Γ := by
  rw [← expand_eq,expand]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · rw [idle];split <;> simp
  conv_rhs => rw [← card_univ,← Nat.mul_one ((univ : Finset Γ).card)]
  apply card_biUnion_le_card_mul
  intro i _
  split
  · exact card_image_le.trans (table_one _ _ _ _ _)
  simp
end
end R85.Parcel.Dispatch

