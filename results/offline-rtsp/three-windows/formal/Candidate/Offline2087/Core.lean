import Candidate.Offline2087.OddSide
import Candidate.Optimum

/-! One threshold of the odd-cut proof. Edge names index *occurrences*,
so deleting an occurrence never deletes all copies of the same link. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network Price

variable {V A : Type}
def edges (es : List A) (ends : A → Edge V) (choose : A → Bool) :=
  (es.filter choose).map ends
def matchXor (take core wide : A → Bool) :=
  fun i => (take i ^^ core i) && wide i

theorem flips_edges (es : List A) (ends : A → Edge V)
    (choose : A → Bool) (S : V → Bool) :
    flips S (edges es ends choose) = Join.toggle es (fun i => choose i && crosses S (ends i)) := by
  unfold edges flips;rw [Join.toggle_map,Join.toggle_filter];rfl

theorem crossing_difference {es : List A} {ends : A → Edge V}
    {take core wide : A → Bool} {S : V → Bool}
    (relevant : ∀ i ∈ es, crosses S (ends i)=true → wide i=true)
    (yes : flips S (edges es ends take)=true)
    (no : flips S (edges es ends core)=false) :
    1 ≤ mass S (buy (edges es ends (matchXor take core wide))) := by
  rw [flips_edges] at yes no
  have d := Join.toggle_xor es (fun i => take i && crosses S (ends i))
    (fun i => core i && crosses S (ends i))
  rw [yes,no] at d
  obtain ⟨i,m,p⟩ := Join.toggle_witness d
  have x : crosses S (ends i)=true := by
    cases e : crosses S (ends i) <;> simp [e] at p ⊢
  have c : matchXor take core wide i=true := by
    rw [matchXor,relevant i m x]
    rw [x] at p
    simpa using p
  exact crosses_paid (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨m,c⟩,rfl⟩) x

variable [DecidableEq V]

def nearest (pool : List V) (d : Space V) (r : V) (low : V → Bool) (v : V) :=
  if low v then v else cheapest (d.d v) r (pool.filter low)

variable {pool : List V} {r : V} {low : V → Bool} {g : Graph V} {d : Space V}

theorem nearest_escape (full : ∀ v, v ∈ pool) (d : Space V) (home : low r=true)
    (parent : ∀ v, indeg v g ≤ 1)
    (leaf : ∀ v, low v=false → 0 < indeg v g → 0 < outdeg v g) :
    Escape d g low (nearest pool d r low) := by
  refine ⟨?_,fun v e => by rw [nearest,ite_eq_left e],?_,parent,leaf⟩
  · intro v
    rw [nearest]
    split
    · assumption
    · rcases List.mem_cons.mp (cheapest_mem (d.d v) r (pool.filter low)) with t|k
      · rw [t];exact home
      · exact (List.mem_filter.mp k).2
  · intro v w m
    rw [nearest]
    split
    · rw [d.diag];exact d.pos ..
    · exact cheapest_le (d.d v) r _ (.tail _ (List.mem_filter.mpr ⟨full w,m⟩))

theorem lipschitz {near : V → V} (h : Escape d g low near) (e : Edge V) :
    -(fare d e) ≤ potential (distTo d near) e ∧ potential (distTo d near) e ≤ fare d e := by
  have z (x y : V) : d.d x (near x) ≤ d.d x y + d.d y (near y) :=
    Rat.le_trans (h.cheapest x _ (h.enters y)) (d.tri ..)
  have a := z e.1 e.2
  have b := z e.2 e.1
  rw [d.symm e.2 e.1] at b
  unfold potential distTo fare
  grind

def patch (pool : List V) (es : List A) (ends : A → Edge V)
    (take core wide : A → Bool) (low : V → Bool) (near : V → V) :=
  aux pool (edges es ends core) low near ++ edges es ends (matchXor take core wide)

theorem patch_cut {es : List A} {ends : A → Edge V} {near : V → V}
    {take core wide : A → Bool} {S : V → Bool}
    (full : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (h : Escape d (edges es ends core) low near)
    (closed : ∀ v, low v=true → S v=false)
    (rel : ∀ i ∈ es, crosses S (ends i)=true → wide i=true)
    (oddCut : flips S (edges es ends take)=true) :
    1 ≤ mass S (buy (patch pool es ends take core wide low near)) := by
  rw [patch,show ∀ g k : Graph V, buy (g++k) = buy g ++ buy k by
    intros;simp only [buy,issue,List.map_append],append_mass]
  cases q : flips S (edges es ends core)
  · exact Rat.le_trans (crossing_difference rel oddCut q)
      (by have := mass_nn S (buy_funded (aux pool (edges es ends core) low near));grind)
  · exact Rat.le_trans (aux_pays full nd h closed q)
      (by have := mass_nn S (buy_funded (edges es ends (matchXor take core wide)));grind)

def atLevel (d : Space V) (ends : A → Edge V) (take core wide : A → Bool)
    (near : V → V) (i : A) :=
  (if core i then potential (distTo d near) (ends i) else 0) +
    (if matchXor take core wide i then fare d (ends i) else 0)

theorem patch_cost {es : List A} {ends : A → Edge V} {near : V → V}
    (take core wide : A → Bool) (full : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (h : Escape d (edges es ends core) low near) :
    price d (buy (patch pool es ends take core wide low near)) ≤
      sumOn es (atLevel d ends take core wide near) := by
  rw [buy_price,patch,sum_append]
  apply Rat.le_trans (Rat.add_le_add_right.mpr (aux_price full nd h))
  unfold edges atLevel
  rw [sumOn_add,sum_map,sum_map,Join.sum_mask,Join.sum_mask]
  exact Rat.le_refl

end Offline2087.Payment
