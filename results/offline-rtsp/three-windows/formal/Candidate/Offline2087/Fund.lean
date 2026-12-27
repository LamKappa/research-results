import Candidate.Offline2087.Atoms
import Candidate.Offline2087.Shift

/-! Finite capacity mixtures. The charges and the cut masses in a mixture
are computed from the exact same weighted list of edge copies. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network Price

theorem sum_mean {A : Type} (a : Law) (l : List A) (f : A → Sample) :
    sumOn l (fun v => a.mean (f v)) = a.mean (fun s => sumOn l (fun v => f v s)) := by
  induction l with
  | nil => exact (a.const 0).symm
  | cons x l ih =>
    change a.mean (f x)+sumOn l _ = a.mean (fun s => f x s+sumOn l (fun v => f v s))
    rw [ih,a.add]

theorem sum_one {A : Type} [DecidableEq A] {l : List A} (nd : l.Nodup)
    {x : A} (m : x ∈ l) (f : A → Rat) :
    sumOn l (fun v => if x=v then f v else 0) = f x := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    change (if x=v then _ else _) + sumOn l _ = _
    obtain ⟨n,k⟩ := List.nodup_cons.mp nd
    by_cases t : x=v
    · subst v
      have q : sumOn l (fun v => if x=v then f v else 0) = 0 :=
        Eq.trans (sumOn_congr l (g:=fun _ => 0)
          (fun v h => ite_eq_right (by intro eq;subst v;contradiction))) (all_zero _)
      rw [q,ite_eq_left rfl,Rat.add_zero]
    · rw [ite_eq_right t,Rat.zero_add]
      exact ih k ((List.mem_cons.mp m).resolve_left t)

theorem member_le {A : Type} {l : List A} {f : A → Rat} {x : A}
    (nn : ∀ a ∈ l, 0 ≤ f a) (m : x ∈ l) : f x ≤ sumOn l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have z : ∀ y ∈ l, 0 ≤ f y := fun _ k => nn _ (.tail _ k)
    have k := nn a (.head _)
    have g := nn_sum z
    change _ ≤ f a+sumOn l f
    rcases List.mem_cons.mp m with rfl|t
    · grind
    · have := ih z t;grind

variable {V : Type} {l m : Fund V}

def scale (b : Rat) (l : Fund V) : Fund V := l.map fun t => (t.1,b*t.2)
def issue (g : Graph V) (w : Edge V → Rat) : Fund V := g.map fun e => (e,w e)
def buy (g : Graph V) : Fund V := issue g (fun _ => 1)

theorem append_funded (h : funded l) (k : funded m) : funded (l++m) :=
  fun a q => (List.mem_append.mp q).elim (h a) (k a)
theorem append_price (d : Space V) (l m : Fund V) :
    price d (l++m)=price d l+price d m := sum_append .. 
theorem append_mass (S : V → Bool) (l m : Fund V) :
    mass S (l++m)=mass S l+mass S m := sum_append ..

theorem scale_funded (h : funded l) {b : Rat} (k : 0 ≤ b) : funded (scale b l) := by
  intro a q;obtain ⟨t,p,rfl⟩ := List.mem_map.mp q
  exact Rat.mul_nonneg k (h t p)
theorem scale_price (d : Space V) (b : Rat) (l : Fund V) : price d (scale b l) = b*price d l := by
  unfold price scale
  rw [sum_map,←sum_left]
  apply sumOn_congr;intro a _;exact Rat.mul_assoc ..
theorem scale_mass (S : V → Bool) (b : Rat) (l : Fund V) : mass S (scale b l) = b*mass S l := by
  unfold scale mass
  rw [sum_map,←sum_left]
  apply sumOn_congr;intro a _
  unfold cash;dsimp only
  split <;> grind

theorem issue_funded {g : Graph V} {w : Edge V → Rat}
    (h : ∀ e ∈ g, 0 ≤ w e) : funded (issue g w) := by
  intro a m;obtain ⟨e,k,rfl⟩ := List.mem_map.mp m;exact h _ k

theorem issue_price (d : Space V) (g : Graph V) (w : Edge V → Rat) :
    price d (issue g w) = pay g w (fare d) := by unfold price issue;rw [sum_map];rfl

theorem issue_mass (S : V → Bool) (g : Graph V) (w : Edge V → Rat) :
    mass S (issue g w) = boundary g w S := by
  unfold mass issue boundary;rw [sum_map]
  apply sumOn_congr;intro e _
  simp only [cash,crosses,edgeCut]
  grind

theorem buy_funded (g : Graph V) : funded (buy g) := issue_funded (fun _ _ => by grind)
theorem buy_price (d : Space V) (g : Graph V) :
    price d (buy g) = sumOn g (fare d) := by
  rw [buy,issue_price,pay];simp only [Rat.one_mul]
theorem cash_nn {S : V → Bool} (h : funded l) (a : Atom V) (m : a ∈ l) :
    0 ≤ cash S a := by unfold cash;split;exact h a m;exact Rat.le_refl
theorem mass_nn (S : V → Bool) (h : funded l) : 0 ≤ mass S l := nn_sum (cash_nn h)
theorem crosses_paid {g : Graph V} {S : V → Bool} {e : Edge V}
    (m : e ∈ g) (h : crosses S e = true) : 1 ≤ mass S (buy g) := by
  have p := member_le (cash_nn (S:=S) (buy_funded g))
    (x:=(e,1)) (List.mem_map.mpr ⟨_,m,rfl⟩)
  rwa [show cash S (e,1) = 1 from ite_eq_left h] at p

theorem complement (S : V → Bool) (l : Fund V) :
    mass (fun x => !(S x)) l = mass S l := by
  apply sumOn_congr
  intro a _
  simp only [cash,crosses]
  grind

theorem flip_complement (S : V → Bool) (g : Graph V) :
    flips (fun x => !(S x)) g = flips S g := by
  apply Join.toggle_agree;intro a _;grind

variable [DecidableEq V]

def density (l : Fund V) (e : Edge V) := sumOn l (fun t => if t.1=e then t.2 else 0)
def combine (pool : List V) (a : Law) (F : Rat → Fund V) :=
  issue (complete pool) (fun e => a.mean (fun t => density (F t) e))

theorem integrate_price (pool : List V) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (f : Edge V → Rat) (l : Fund V) :
    sumOn (complete pool) (fun e => density l e * f e) =
    sumOn l (fun a => a.2 * f a.1) := by
  simp only [density,←sum_scale]
  rw [commute (complete pool) l (fun e a => (if a.1=e then a.2 else 0)*f e)]
  apply sumOn_congr
  intro a _
  rw [←sum_one (simple_edges nd) (Stored.all_edges pool all a.1)
    (fun e => a.2 * f e)]
  apply sumOn_congr;intro e _
  split <;> grind

theorem combine_funded (pool : List V) (a : Law) (F : Rat → Fund V)
    (fund : ∀ s, funded (F s)) : funded (combine pool a F) := by
  apply issue_funded
  intro e _
  apply a.lo
  intro s
  apply nn_sum
  intro z h;split
  · exact fund s z h
  · exact Rat.le_refl

theorem combine_weight (pool : List V) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (a : Law) (F : Rat → Fund V) (f : Edge V → Rat) :
    sumOn (combine pool a F) (fun t => t.2*f t.1) =
      a.mean (fun s => sumOn (F s) (fun t => t.2*f t.1)) := by
  unfold combine issue
  rw [sum_map]
  simp only [←a.right]
  rw [sum_mean]
  exact a.same (fun s => integrate_price pool all nd f (F s))

theorem combine_price (pool : List V) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (a : Law) (F : Rat → Fund V) (d : Space V) :
    price d (combine pool a F) = a.mean (fun s => price d (F s)) :=
  combine_weight pool all nd a F (fare d)

theorem combine_mass (pool : List V) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (a : Law) (F : Rat → Fund V) (S : V → Bool) :
    mass S (combine pool a F) = a.mean (fun s => mass S (F s)) := by
  let f : Edge V → Rat := fun e => if crosses S e then 1 else 0
  have h (l : Fund V) : mass S l = sumOn l (fun t => t.2*f t.1) := by
    apply sumOn_congr;intro t _;unfold cash f;split <;> grind
  simp only [h]
  exact combine_weight pool all nd a F f
end Offline2087.Payment
