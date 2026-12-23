import Candidate.PlayFirstBits
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}

variable {N M : Nat}

omit [DecidableEq V] in
theorem length_cap (w : ∀ x y, width (d.d x y) ≤ N) (x : V) (l : List V) :
    width (length d x l) ≤ width 0+l.length*(N+1) := by
  induction l generalizing x with
  | nil => rw [empty_length,List.length_nil,Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | cons y l ih =>
    have k := width_add (d.d x y) (length d y l)
    have := w x y;have := ih y
    rw [next_length,List.length_cons,Nat.succ_mul];omega

omit [DecidableEq V] in
theorem charged_size (d : Space V) (x : V) (l : List V)
    (w : ∀ x y, width (d.d x y) ≤ N) {B : Rat} (price : width B ≤ M) :
    width (B+overTime d x B l) ≤ M+width 0+(l.length+1)*(N+1) := by
  by_cases k : via d x x l ≤ B
  · have e : B+overTime d x B l=B := by unfold overTime;grind
    rw [e];omega
  · have e : B+overTime d x B l=via d x x l := by unfold overTime;grind
    rw [e]
    have b := length_cap w x (l++[x])
    rw [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at b
    unfold via;omega

theorem visit_size (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (nn : 0 ≤ q) (w : ∀ x y, width (d.d x y) ≤ N)
    (cash : ∀ a ∈ labelList se t, width (spareFor d pool se t a q) ≤ M)
    (r : V → Rat) (x : V) (time : Rat) :
    width (stopAt d pool se s t o q r x time).1 ≤ M+width 0+(pool.length+1)*(N+1) := by
  unfold stopAt
  cases e : house d se t x with
  | none =>
    change width (0:Rat) ≤ _
    omega
  | some a =>
    have z := h.assembly.coarse.ok.label e
    have keep := (first_legal h all z nn r time).partition
    have nd := (List.nodup_append.mp (keep.symm.nodup (ring_valid h all z).2.1)).1
    have cap := (Join.use_bits h.nd nd (fun x _ => all x)).length_eq.symm
    have size := Nat.le_trans (Nat.le_of_eq cap) (List.length_filter_le ..)
    exact Nat.le_trans (charged_size _ _ _ w (cash a z))
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.succ_le_succ size)))

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {se : ∀ i, List (Geo.Ball (V i))} {lower upper : ∀ i, Geo.Stage (V i)}
    {label : ∀ i, Geo.Ball (V i)} {r : ∀ i, V i → Rat} {time K : I → Rat}
    {left : ∀ i, V i → List (V i)}

variable {H line done : ∀ i, List (V i)} {look : ∀ i, V i → Rat}


theorem Ground.visitBound (g : Ground n s d pool se) (_a : Scan n s se lower)
    (b : Scan n s se upper) (_root0 : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i)) (nn : ∀ i, 0 ≤ q i) :
    ∃ k, Bounded n k ∧ ∀ i r x t,
      OnlineRTSP.width (Geo.stopAt (d i) (pool i) (se i) (lower i) (upper i) (o i) (q i) r x t).1 ≤ k i := by
  obtain ⟨w,cap,bound⟩ := g.vertices.edgeBits g.metric
  have reserve := (g.labels b).save (f:=fun i a => Geo.spareFor (d i) (pool i) (se i) (upper i) a (q i))
    (fun ⦃_ _⦄ p x ctx v => ((g.pull p ctx).spare (b.pull p ctx) (share.pull p ctx) v).calc)
  have one := Bounded.const n 1
  have cost := (reserve.bound.plus (Bounded.const n (OnlineRTSP.width 0))).plus
    ((g.vertices.unary.bound.plus one).times (cap.plus one))
  refine ⟨_,cost,?_⟩
  intro i r x t
  exact Geo.visit_size (data i) (g.vertices.full i) (nn i) (bound i) (fun a m =>
    Nat.le_trans (rwidth (Geo.spareFor (d i) (pool i) (se i) (upper i) a (q i))).1
      (saved_at (fun a => Geo.spareFor (d i) (pool i) (se i) (upper i) a (q i)) m)) r x t

end OnlineRTSP.Bit
