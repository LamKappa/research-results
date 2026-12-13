import Steiner.Postorder

namespace KSum.BT

open Table BTree

namespace GraphData
variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {x : ∀ i, V i} {l r : ∀ i, List (Row (V i))}

theorem rowOffer (g : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x)
    {q : ∀ i, Row (V i)} (hq : Fast Γ q) :
    Fast Γ (fun i => Table.offer (Distance.distance (G i) (es i) (c i)) (x i) (q i)) :=
  (g.distance he hx hq.snd.shapeRoot).optionMap (fun i d => ((q i).1 + d, (q i).2))
    (fun u _ hd _ => ((hq.fst.via u).qadd hd).pair (hq.snd.via u))

theorem rowBest (g : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x) (hl : Fast Γ l) :
    Fast Γ (fun i => Table.best (Distance.distance (G i) (es i) (c i)) (x i) (l i)) := by
  unfold Table.best
  apply Fast.argmin _ _ (fun _ _ hp _ => hp.fst)
  apply hl.filterMap
  intro Δ u q hq _
  exact (g.via u).rowOffer (he.via u) (hx.via u) hq

theorem rowCombine (g : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x)
    (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => Table.combine (Distance.distance (G i) (es i) (c i)) (l i) (r i) (x i)) := by
  apply (g.rowBest he hx hl).optionCases
  · intro Δ u h
    exact (Fast.none (A := fun i => Row (V (u i)))).congr
      (fun i => by rw [Table.combine,h i])
  · intro Δ u a ha h
    apply ((g.rowBest he hx hr).via u).optionCases
    · intro Θ v j
      exact (Fast.none (A := fun i => Row (V (u (v i))))).congr
        (fun i => by rw [Table.combine,h (v i),j i])
    · intro Θ v b hb j
      exact (((ha.fst.via v).qadd hb.fst).pair
        ((hx.via (u.comp v)).shapeJoin (ha.snd.via v) hb.snd)).some.congr
          fun i => by rw [Table.combine,h (v i),j i]; rfl

end GraphData

namespace TableSpace

open BitSizes
variable {V E C : Type} [Fintype V] [Enc V] [DecidableEq V] [DecidableEq C]
    {G : Network V E} {es : List E} {c : E → ℚ} {vs ts : List V} {code : V → C}
    {p : Pattern C} {b h : ℕ} {q : Row V}

theorem cell (bc : ∀ e ∈ es, size (c e) ≤ b) (hh : p.height ≤ h)
    (hq : q ∈ Table.solve (Distance.distance G es c) vs ts code p) :
    size q ≤ 2 + dpBound (2 ^ h) es.length b +
      2 ^ h * (2 * (4 + size (Finset.univ : Finset V))) := by
  obtain ⟨t,_,e,f,_⟩ := Table.solve_sound _ _ _ _ _ hq
  have hq' : q.2.height ≤ h := by
    rw [← e,shape_height,← pattern_height code t,f]
    exact hh
  have hb := Binary.shape_bytes (size (Finset.univ : Finset V)) size_univ q.2
  exact Nat.add_le_add (Nat.add_le_add_left (dp_row bc hh hq) _)
    (((Nat.le_add_right ..).trans hb).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hq')))

end TableSpace

namespace GraphData
variable {Γ : Scope} {V E C : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (C i)]
    [∀ i,Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {vs ts : ∀ i, List (V i)} {code : ∀ i, V i → C i}
    {p : ∀ i, Pattern (C i)} {h : Γ.I → ℕ}

theorem placement (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (he : Fast Γ es) (hv : Fast Γ vs) (ht : Fast Γ ts)
    (hc : Fast Γ code) (hp : Fast Γ p) (sh : Height Γ h) (hh : ∀ i, (p i).height ≤ h i) :
    Fast Γ (fun i =>
      Table.solve (Distance.distance (G i) (es i) (c i)) (vs i) (ts i) (code i) (p i)) := by
  refine Fast.postorder (fun i => Binary.pats (C i)) hp
    (fun i x => x.height ≤ h i)
    (fun i => Table.solve (Distance.distance (G i) (es i) (c i)) (vs i) (ts i) (code i))
    hh ?_ ?_ ?_ ?_
  · intro i b l r q
    change max l.height r.height + 1 ≤ h i at q
    constructor <;> omega
  · obtain ⟨b,sb,hb⟩ := g.priceBound he
    have sc := BitSizes.dpBound_poly sh.leaves he.listLength sb
    have ss := sh.leaves.mul (((Poly.const 4).add dv.space).scale 2)
    have bound := ((Poly.const 2).add sc).add ss
    refine ⟨_,((hv.listLength.add ht.listLength).mul ((Poly.const 2).add bound)).plus 2,?_⟩
    intro i x hx
    have hl := (Table.solve_length (Distance.distance (G i) (es i) (c i))
      (vs i) (ts i) (code i) x).trans
        (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    exact (size_list _ _ (fun _ hq => TableSpace.cell (hb i) hx hq)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  · intro Δ u a ha _
    have good := (ht.via u).filter (fun i v => decide (code (u i) v = a i)) (fun v _ hv _ =>
      ((hc.via (u.comp v)).lookup hv).eq (ha.via v))
    exact good.map (fun _ x => ((0 : ℚ), Shape.leaf x)) fun _ _ hx _ =>
      (Fast.const 0).pair hx.shapeLeaf
  · intro Δ u _ l r _ _ _ fl fr _
    change Fast Δ (fun i => Table.solve _ _ _ _ (Pattern.join (l i) (r i)))
    simp only [Table.solve]
    apply (hv.via u).filterMap
    intro Θ v x hx _
    exact (g.via (u.comp v)).rowCombine (he.via (u.comp v)) hx (fl.via v) (fr.via v)

end GraphData

end KSum.BT

namespace KSum.BT
open Table

namespace PatternSpace
variable {A : Type} {pal : List A} {n : ℕ} {p : Pattern A}

theorem labels (h : p ∈ patterns pal n) : ∀ a ∈ p.labels, a ∈ pal := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    intro x hx
    exact (List.mem_singleton.mp hx).symm ▸ ha
  | succ n ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      intro x hx
      exact (List.mem_singleton.mp hx).symm ▸ ha
    · obtain ⟨l,hl,hs⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      intro a ha
      exact (List.mem_append.mp ha).elim (ih hl _) (ih hr _)

theorem width [Enc A] (pal : List A) {n h : ℕ} (hn : n ≤ h) :
    size (patterns pal n) ≤ (pal.length+1)^(2^h) * (2 + 2^h*(10+size pal))+2 := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have len := ((Nat.le_succ _).trans (patterns_count pal n)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hpow)
  refine (size_list _ (2^h * (10+size pal)) ?_).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ len) _)
  intro p hp
  have hg := Binary.pat_bytes (size pal) p (fun a ha => size_mem (labels hp a ha))
  exact ((Nat.le_add_right _ _).trans hg).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ((patterns_height hp).trans hn)))
end PatternSpace

variable {Γ : Scope} {C : Γ.I → Type} [∀ i, Enc (C i)] {pal : ∀ i, List (C i)} {h : Γ.I → ℕ}

theorem Fast.patterns (hp : Fast Γ pal) (hh : Fast Γ h) (sh : Height Γ h)
    (count : Small Γ (fun i => ((pal i).length+1)^(2^h i))) :
    Fast Γ (fun i => Table.patterns (pal i) (h i)) := by
  have leaves := hp.map (fun _ => Pattern.leaf) (fun _ _ x _ => x.patLeaf)
  have sc := sh.leaves.mul ((Poly.const 10).add hp.space)
  refine hh.iter sh.levels (fun i => Table.patterns (pal i)) leaves
    ⟨_,(count.mul ((Poly.const 2).add sc)).plus 2,
      fun _ _ he => PatternSpace.width _ he⟩ ?_
  intro Δ u j _ _ sub
  exact (leaves.via u).append (sub.flatMap
    (fun i l => (Table.patterns (pal (u i)) (j i)).map (Pattern.join l))
    (fun v l hl _ => (sub.via v).map (fun i => Pattern.join (l i))
      (fun w _ hr _ => (hl.via w).patJoin hr)))

namespace GraphData
variable {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {vs ts : ∀ i, List (V i)} {code : ∀ i, V i → C i}

theorem layouts (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (he : Fast Γ es) (hv : Fast Γ vs) (ht : Fast Γ ts)
    (hc : Fast Γ code) (hp : Fast Γ pal) (hh : Fast Γ h) (sh : Height Γ h)
    (count : Small Γ (fun i => ((pal i).length+1)^(2^h i))) :
    Fast Γ (fun i => Table.enumerate (G i) (es i) (c i) (vs i) (ts i)
      (h i) (code i) (pal i)) := by
  unfold Table.enumerate
  apply (hp.patterns hh sh count).flatMap
  intro Δ u p fp mp
  exact ((g.via u).placement (dv.via u) (he.via u) (hv.via u) (ht.via u) (hc.via u)
    fp (sh.via u) (fun i => Table.patterns_height (mp i))).map
      (fun _ => Prod.snd) (fun _ _ x _ => x.snd)

end GraphData
end KSum.BT

namespace KSum.BT
namespace Precision
open PerfectHash Colors

def width (h : ℕ) := 2 ^ h * h
def bins (h : ℕ) := colors (budget h (width h))
def tables (h : ℕ) := (bins h ^ width h + 1) ^ (2 ^ h)
def allowance (h : ℕ) := 2 ^ (2 ^ (8*h))

/-- The allowances bound the number of actual rows of the pattern
enumerator, independently of the vertex and edge counts. -/
theorem tables_le (h : ℕ) : tables h ≤ allowance h := by
  by_cases h0 : h=0
  · subst h; decide
  let p := 2^h
  let m := width h
  have hp : 2 ≤ p := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ h by omega)
  have hs : h ≤ p := Nat.lt_two_pow_self.le
  have hm : m ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hs
  have h3 : p*m ≤ p^3 := by
    rw [show p^3 = p*p^2 by ring]; exact Nat.mul_le_mul_left _ hm
  have h6 : (p*m)^2 ≤ p^6 := by
    rw [show p^6 = (p^3)^2 by ring]; exact Nat.pow_le_pow_left h3 _
  have hc : bins h ≤ p^9 := by
    have h7 : 7 ≤ p^3 := (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_left hp _)
    calc
      6 * (p*m)^2 + 1 ≤ 7 * p^6 := by have := Nat.one_le_pow 6 p (by omega); omega
      _ ≤ p^3 * p^6 := Nat.mul_le_mul_right _ h7
      _ = p^9 := by ring
  have hb : bins h ^ m + 1 ≤ p ^ (9*m+1) := by
    have h1 := Nat.pow_le_pow_left hc m
    have ht : 1 ≤ (p ^ 9)^m := Nat.one_le_pow _ _ (by positivity)
    rw [pow_succ,pow_mul]
    exact (show _ ≤ (p^9)^m * 2 by omega).trans (Nat.mul_le_mul_left _ hp)
  have hexp : h*((9*m+1)*p) ≤ p^8 := by
    have top : h*((9*m+1)*p) ≤ 9*p^4+p^2 := by
      calc
        _ ≤ p*((9*p^2+1)*p) := Nat.mul_le_mul hs (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    have h2 : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4 : 10 ≤ p^4 := (by decide : 10 ≤ 2^4).trans (Nat.pow_le_pow_left hp _)
    calc
      _ ≤ 10*p^4 := by omega
      _ ≤ p^4*p^4 := Nat.mul_le_mul_right _ h4
      _ = p^8 := by ring
  calc
    _ ≤ (p ^ (9*m+1))^p := Nat.pow_le_pow_left hb _
    _ = 2^(h*((9*m+1)*p)) := by rw [pow_mul 2 h,pow_mul]
    _ ≤ 2^(p^8) := Nat.pow_le_pow_right (by decide) hexp
    _ = allowance h := by rw [allowance,Nat.mul_comm 8 h,pow_mul]

end Precision
open Precision

def Budget (Γ : Scope) (h : Γ.I → ℕ) := Small Γ (fun i => allowance (h i))

namespace Budget
variable {Γ Δ : Scope} {h : Γ.I → ℕ}

theorem via (x : Budget Γ h) (u : Sub Δ Γ) : Budget Δ (fun i => h (u i)) :=
  Poly.down x u

theorem tablesBound (x : Budget Γ h) : Small Γ (fun i => tables (h i)) :=
  Poly.mono x fun _ => tables_le _

theorem height (x : Budget Γ h) : Height Γ h :=
  Poly.mono x fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide)))

theorem widthBound (x : Budget Γ h) : Small Γ (fun i => Precision.width (h i)) :=
  x.height.leaves.mul x.height.levels

theorem paletteBound (x : Budget Γ h) :
    Small Γ (fun i => bins (h i) ^ Precision.width (h i)) :=
  x.tablesBound.mono fun i => (Nat.le_succ _).trans
    (Nat.le_self_pow (n := 2^h i) (by positivity) _)

theorem binsBound (x : Budget Γ h) : Small Γ (fun i => bins (h i)) :=
  (((x.height.leaves.mul x.widthBound).pow 2).scale 6).plus 1

theorem getWidth (x : Budget Γ h) (f : Fast Γ h) : Fast Γ (fun i => Precision.width (h i)) :=
  (f.pow2 x.height.levels).nmul f

theorem getBins (x : Budget Γ h) (f : Fast Γ h) : Fast Γ (fun i => bins (h i)) := by
  have r := (f.pow2 x.height.levels).nmul (x.getWidth f)
  exact (((Fast.const 6).nmul (r.nmul r)).nadd (Fast.const 1)).congr
    (fun i => by rw [bins,PerfectHash.colors,Colors.budget,pow_two])

end Budget
end KSum.BT

namespace KSum.BT
open Colors

theorem vectorLength {c j : ℕ} {v : List (Fin c)} (hv : v ∈ vectors c j) :
    v.length = j := by
  induction j generalizing v with
  | zero => rw [List.mem_singleton.mp hv]; rfl
  | succ j ih =>
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [List.length_cons,ih hx]

theorem vectorWidth {j m c : ℕ} (hc : 0 < c) (hj : j ≤ m) :
    size (vectors c j) ≤ c^m * (2+(m*(2+(5+2*c))+2)) + 2 := by
  refine (size_list _ (m*(2+(5+2*c))+2) ?_).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ ((vectors_length _ _).le.trans (Nat.pow_le_pow_right hc hj))) _)
  intro x hx
  refine (size_list x (5+2*c) (fun a _ => Iter.size_index a.isLt.le)).trans ?_
  rw [vectorLength hx]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _

namespace Fast
variable {Γ : Scope} {m c : Γ.I → ℕ}
theorem colorVectors (hm : Fast Γ m) (hc : Fast Γ c)
    (sm : Small Γ m) (sc : Small Γ c) (cp : ∀ i, 0 < c i)
    (bound : Small Γ (fun i => (c i)^(m i))) :
    Fast Γ (fun i => vectors (c i) (m i)) := by
  have size := (sm.mul ((Poly.const 2).add ((Poly.const 5).add (sc.scale 2)))).plus 2
  refine hm.iter sm (fun i => vectors (c i)) (Fast.nil.singleton)
    ⟨_,(bound.mul ((Poly.const 2).add size)).plus 2,
      fun i _ h => vectorWidth (cp i) h⟩ ?_
  intro Δ u j _ _ sub
  exact ((hc.finRange sc).via u).flatMap (fun i x => (vectors (c (u i)) (j i)).map (List.cons x))
    fun v x hx _ => (sub.via v).map (fun i => List.cons (x i))
      fun w _ hr _ => (hx.via w).cons hr

variable {V : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, DecidableEq (V i)]
    {vs : ∀ i, List (V i)} {x : ∀ i, V i}

theorem idxOf (hv : Fast Γ vs) (hx : Fast Γ x) :
    Fast Γ (fun i => (vs i).idxOf (x i)) := by
  let step := fun i (a : V i) (n : ℕ) => if a=x i then 0 else n+1
  have formula (i : Γ.I) (l : List (V i)) : l.foldr (step i) 0 = l.idxOf (x i) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [step,List.foldr_cons,ih,List.idxOf_cons,beq_iff_eq]
  have bound : SuffixBound Γ vs (fun _ => (0 : ℕ)) step := by
    refine ⟨_,(Poly.const 5).add (hv.listLength.scale 2),?_⟩
    intro i s hs
    rw [formula]
    exact Iter.size_index (List.idxOf_le_length.trans hs.length_le)
  exact (hv.foldr (const 0) step bound (fun u _ _ ha hn _ _ =>
    Fast.ite (ha.eq (hx.via u)) (const 0) (hn.nadd (const 1)))).congr fun i => formula i _

theorem position (hv : Fast Γ vs) (hx : Fast Γ x) :
    Fast Γ (fun i => Colors.index (vs i) (x i)) :=
  (hv.idxOf hx).of_put fun _ => rfl

theorem colorCode [∀ i, Fintype (V i)] (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hv : Fast Γ vs) (hm : Fast Γ m) (sm : Small Γ m)
    {row : ∀ i, Fin (m i) → V i → V i} (hr : Fast Γ row)
    {slope : ∀ i, Fin ((vs i).length+1) → Fin (c i)} (hs : Fast Γ slope) :
    Fast Γ (fun i => Colors.code (vs i) (row i) (slope i)) := by
  refine dv.tabulate _ ?_
  intro Δ u y hy
  refine (hm.via u).ofFn (sm.down u) _ ?_
  intro Θ v j hj
  let z := u.comp v
  have a := ((hr.via z).lookup hj).lookup (hy.via v)
  exact (hs.via z).lookup ((hv.via z).position a)

open PerfectHash
theorem hashFamily {n k : Γ.I → ℕ} (hn : Fast Γ n) (sn : Small Γ n)
    (hc : Fast Γ (fun i => colors (k i))) (sc : Small Γ (fun i => colors (k i))) :
    Fast Γ (fun i => family (n i) (k i)) := by
  have dom := hn.domFin sn
  have hn' := hn.nadd (const 1)
  have period := hc.nmul hn'
  have ps := sc.mul (sn.plus 1)
  refine piecewise (fun i => n i ≤ colors (k i)) (hn.nle hc) ?_ ?_
  · intro Δ u h
    let f := fun (i : Δ.I) (x : Fin (n (u i))) =>
      (⟨x.val,lt_of_lt_of_le x.isLt (h i)⟩ : Fin (colors (k (u i))))
    exact ((dom.via u).tabulate f (fun _ _ hx => hx.of_put fun _ => rfl)).singleton.congr
      (fun i => by rw [family,dite_eq_left (h i)])
  · intro Δ u h
    refine ((period.range ps).via u).map (fun i => color (n (u i)) (k (u i))) ?_ |>.congr
      (fun i => by rw [family,dite_eq_right (h i)]; rfl)
    intro Θ v s hs _
    refine (dom.via (u.comp v)).tabulate _ ?_
    intro Λ w x hx
    let z := u.comp (v.comp w)
    exact ((((hs.via w).nmul hx.val).nmod (period.via z)).ndiv
      (hn'.via z)).of_put fun _ => rfl

end Fast
end KSum.BT
