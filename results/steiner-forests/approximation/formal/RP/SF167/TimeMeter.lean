import RP.SF167.TimeTapes
namespace Tempo
open Finset QCode
def Meter {I : Type} (m : Scale) (x : I → Word) (n : I → ℕ) :=
  Ready m x (fun i => List.range (n i))
variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I} {n k : I → ℕ}
    {l : ∀ i,List (A i)} {S : ∀ i,Finset (A i)}

theorem Ready.count (h : Ready m x l) : Meter m x (fun i => (l i).length) := h.range
theorem Ready.amount (h : Ready m x S) : Meter m x (fun i => (S i).card) :=
  h.serial.range.change fun _ => congrArg List.range (length_serial _)

namespace Meter
theorem list (h : Meter m x n) : Ready m x (fun i => List.range (n i)) := h
theorem via (h : Meter m x n) (r : Refines m x y j) : Meter m y (fun i => n (j i)) :=
  h.list.via r
theorem fixed (m : Scale) (x : I → Word) (n : ℕ) : Meter m x (fun _ => n) := Ready.fixed _ _ _
theorem ready (h : Meter m x n) : Ready m x n :=
  h.list.length.change fun _ => List.length_range
theorem small (h : Meter m x n) : Small (fun i => m.size (x i)) n :=
  h.list.lengthBound.mono fun _ => List.length_range.ge
theorem add (h : Meter m x n) (e : Meter m x k) : Meter m x (fun i => n i+k i) :=
  (h.list.append e.list).range.change fun _ => by rw [List.length_append,List.length_range,
    List.length_range]
theorem mul (h : Meter m x n) (e : Meter m x k) : Meter m x (fun i => n i*k i) :=
  (h.list.pairList e.list).range.change fun _ => by rw [List.length_product,List.length_range,
    List.length_range]
theorem pow (h : Meter m x n) (d : ℕ) : Meter m x (fun i => (n i)^d) := by
  induction d with
  | zero => simpa only [pow_zero] using fixed m x 1
  | succ d ih => simpa only [pow_succ] using ih.mul h
theorem change (h : Meter m x n) (he : ∀ i,n i=k i) : Meter m x k :=
  h.list.change fun i => congrArg List.range (he i)
theorem smaller (h : Meter m x n) (hk : Ready m x k) (he : ∀ i,k i≤n i) : Meter m x k :=
  (h.list.drop (h.ready.subNat hk)).range.change fun i => by
    rw [List.length_drop,List.length_range,Nat.sub_sub_self (he i)]
end Meter

theorem Capped.cycle {p : ∀ i,A i → Prop} {f : ∀ i,A i → A i} {a : ∀ i,A i}
    (hp : Capped m x p) (hn : Meter m x n)
    (ha : Ready m x a) (he : ∀ i k,k ≤ n i → p i ((f i)^[k] (a i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ (b : ∀ t,A (j t)),Ready m y b → (∀ t,p (j t) (b t)) →
      Ready m y (fun t => f (j t) (b t))) :
    Ready m x (fun i => (f i)^[n i] (a i)) :=
  (hp.iterations (f:=f) hn.list ha (fun i k h => he i k (h.trans List.length_range.le)) body).change
    fun _ => by rw [List.length_range]
end Tempo
