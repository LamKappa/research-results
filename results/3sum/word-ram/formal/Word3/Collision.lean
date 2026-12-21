import Word3.Select
import Mathlib.Data.List.Nodup

/-! For each target and each deleted key there is just one possible
complement. The scan does not materialize a Cartesian product. -/
set_option autoImplicit false
namespace Word3.Collision
open Carry Accounting Grouped Labels Readback

variable {H L : Type} [DecidableEq H] [DecidableEq L] {x : Instance} {d n κ w b m : ℕ}

def primaries {l : ℕ} (v : Fin l → ℤ) :=
  (List.finRange l).filter fun i => representative v (v i) == some i

def unique {l : ℕ} (v : Fin l → ℤ) := (primaries v).map v

theorem unique_mem {l : ℕ} {v : Fin l → ℤ} {a : ℤ} : a ∈ unique v ↔ a ∈ keys v := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact mem_keys.mpr ⟨i,e⟩
  · intro h
    obtain ⟨i,hv,hi⟩ := rep_ok h
    exact List.mem_map.mpr ⟨i,by simp [primaries,hi,hv],hi⟩

theorem nodup {l : ℕ} (v : Fin l → ℤ) : (unique v).Nodup := by
  apply List.Nodup.map_on _ ((List.nodup_finRange _).filter _)
  intro i hi j hj e
  simp [e] at hi hj
  exact Option.some.inj (hi.symm.trans hj)

def deleted {l : ℕ} {T : Type} [DecidableEq T] (v : Fin l → ℤ) (f : ℤ → T) :=
  (unique v).filter (collides (keys v) f)

theorem deleted_length {l : ℕ} {T : Type} [DecidableEq T] (v : Fin l → ℤ) (f : ℤ → T) :
    (deleted v f).length ≤ losses (keys v) f := by
  unfold deleted
  rw [← List.toFinset_card_of_nodup ((nodup v).filter (collides (keys v) f))]
  have e : ((unique v).filter (collides (keys v) f)).toFinset =
      (keys v).filter (fun a => collides (keys v) f a) := by
    ext a
    simp [unique_mem]
  rw [e]
  exact dropped_bound _ _

def candidates (x : Instance) (t : Tags H L) (c : ℤ) : Bool → List Pair
  | false => (deleted x.A t.left).map (fun a => (a,c-a))
  | true => (deleted x.B t.right).map (fun z => (c-z,z))

theorem no_repeats (x : Instance) (t : Tags H L) (c : ℤ) (j : Bool) :
    (candidates x t c j).Nodup := by
  cases j
  · exact ((nodup _).filter _).map (fun _ _ h => (Prod.mk.inj h).1)
  · exact ((nodup _).filter _).map (fun _ _ h => (Prod.mk.inj h).2)

def possible (x : Instance) (t : Tags H L) (j : Bool) (r : Pair) : Bool :=
  if j then decide (r.1 ∈ singles (keys x.A) t.left) else decide (r.2 ∈ keys x.B)

def found (x : Instance) (t : Tags H L) (b m : ℕ) (c : ℤ) (q : Pattern d) (j : Bool) :=
  (candidates x t c j).filter fun r => possible x t j r && decide (good b m c q r)

variable [AddCommGroup H] [AddCommGroup L]

theorem found_iff (hx : Admissible x n κ w) (hb : 0 < b) (hd : 4*n^κ < b^(d+1))
    (k : Fin x.c) (t : Tags H L) (q : Pattern d) (j : Bool) (r : Pair) :
    r ∈ found x t b (n^κ) (x.C k) q j ↔
      r ∈ pieces x t (x.C k) (if j then some none else none) ∧ good b (n^κ) (x.C k) q r := by
  have z (h : r ∈ pairsAll x) (hg : good b (n^κ) (x.C k) q r) : r.1+r.2 = x.C k := by
    obtain ⟨ha,hb'⟩ := mem_pairsAll.mp h
    obtain ⟨i,hi⟩ := mem_keys.mp ha
    obtain ⟨j,hj⟩ := mem_keys.mp hb'
    exact ((signed_iff hb hd (hi ▸ hx.valuesA i) (hj ▸ hx.valuesB j) (hx.valuesC k) q).mp hg).1
  rcases r with ⟨a,v⟩
  cases j
  · simp only [found,candidates,deleted,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
      List.mem_map,unique_mem,Prod.mk.injEq,possible,Bool.false_eq_true,
      ↓reduceIte,pieces,left_drop,layout,mem_pairsAll]
    constructor
    · rintro ⟨⟨y,⟨ha,hl⟩,rfl,_⟩,hv,hg⟩
      exact ⟨⟨⟨ha,hv⟩,hl⟩,hg⟩
    · rintro ⟨⟨⟨ha,hv⟩,hl⟩,hg⟩
      have he : a+v = x.C k := z (mem_pairsAll.mpr ⟨ha,hv⟩) hg
      exact ⟨⟨a,⟨ha,hl⟩,rfl,by omega⟩,hv,hg⟩
  · simp only [found,candidates,deleted,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
      List.mem_map,unique_mem,Prod.mk.injEq,possible,↓reduceIte,pieces,right_drop,
      layout,mem_pairsAll,mem_singles]
    constructor
    · rintro ⟨⟨y,⟨hv,hr⟩,_,rfl⟩,⟨ha,hl⟩,hg⟩
      exact ⟨⟨⟨ha,hv⟩,hl,hr⟩,hg⟩
    · rintro ⟨⟨⟨ha,hv⟩,hl,hr⟩,hg⟩
      have he : a+v = x.C k := z (mem_pairsAll.mpr ⟨ha,hv⟩) hg
      exact ⟨⟨v,⟨hv,hr⟩,by omega,rfl⟩,⟨ha,hl⟩,hg⟩


def read (x : Instance) (t : Tags H L) (b m : ℕ) (c : ℤ) (q : Pattern d) (j : Bool) :=
  let entries := found x t b m c q j
  ((entries.map (countWeight x)).sum,(entries.map (valueWeight x)).sum)

theorem read_eq (hx : Admissible x n κ w) (hb : 0 < b) (hd : 4*n^κ < b^(d+1))
    (k : Fin x.c) (t : Tags H L) (q : Pattern d) (j : Bool) :
    read x t b (n^κ) (x.C k) q j =
    tally x b (n^κ) (x.C k) q (pieces x t (x.C k) (if j then some none else none)) := by
  have h (f : Pair → ℤ) :
      ((found x t b (n^κ) (x.C k) q j).map f).sum =
      accepted b (n^κ) (x.C k) q (pieces x t (x.C k) (if j then some none else none)) f := by
    have nd : (found x t b (n^κ) (x.C k) q j).Nodup := (no_repeats _ _ _ _).filter _
    rw [← List.sum_toFinset _ nd, accepted, ← Finset.sum_filter]
    apply congrArg (fun a : Finset Pair => ∑ r ∈ a, f r)
    ext r
    rw [List.mem_toFinset,Finset.mem_filter]
    exact found_iff hx hb hd k t q j r
  exact Prod.ext (h _) (h _)

def access (x : Instance) (b m : ℕ) (c : ℤ) (t : Pattern d → Tags H L) (us : List L) :
    Select.Access d H L :=
  ⟨fun q j => (found x (t q) b m c q j).head?,fun q => Witness.build x (t q),us⟩

theorem ready (hx : Admissible x n κ w) (hb : 0 < b) (hd : 4*n^κ < b^(d+1))
    (k : Fin x.c) (t : Pattern d → Tags H L) {us : List L} (hu : ∀ i, i ∈ us) :
    Select.Ready x b (n^κ) (x.C k) t (access x b (n^κ) (x.C k) t us) := by
  refine ⟨hu,fun _ => Witness.build_lookup _ _,?_⟩
  intro q j he
  obtain ⟨r,hr,hv⟩ := he
  have he' := (found_iff hx hb hd k (t q) q j r).mpr ⟨hr,hv⟩
  cases eq : found x (t q) b (n^κ) (x.C k) q j with
  | nil => simp [eq] at he'
  | cons z zs =>
    have h := (found_iff hx hb hd k (t q) q j z).mp (by simp [eq])
    exact ⟨z,by simp [access,eq],sub x _ _ _ h.1,h.2⟩

end Word3.Collision
