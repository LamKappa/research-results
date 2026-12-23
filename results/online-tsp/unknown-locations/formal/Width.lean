import Sites
namespace UnknownLocations
-- Binary magnitudes. All denominators in this module are analysis witnesses.
def digits (n : Nat) := n.log2+1
def bits (x : Rat) := digits x.num.natAbs + digits x.den
def denProd : List Rat → Nat
  | [] => 1
  | x :: xs => x.den * denProd xs

def space : List Rat → Nat
  | [] => 1
  | x :: xs => bits x + space xs

def fields (A : List Job) := A.flatMap (fun x => x.time :: x.row)
def Grid (d w : Nat) (x : Rat) := ∃ n : Nat, n < 2^w ∧ x*(d : Rat) = n
variable {d w b c : Nat} {x y : Rat} {A B : List Job}

theorem enc (n : Nat) : n < 2^digits n := by
  by_cases h : n = 0
  · subst n; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem num_eq (h : 0 ≤ x) : x*(x.den:Rat) = x.num.natAbs := by
  have ha := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at ha
  have hd : (x.den:Rat) ≠ 0 := by have := Rat.natCast_pos.mpr x.den_pos; grind
  calc
    _ = ((x.num:Rat) / x.den) * x.den := congrArg (fun z : Rat => z * x.den) ha.symm
    _ = (x.num:Rat) := Rat.div_mul_cancel hd
    _ = _ := by rw [← Rat.intCast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]

theorem Grid.zero (d w : Nat) : Grid d w 0 :=
  ⟨0, Nat.two_pow_pos _,by simp⟩

theorem Grid.widen (g : Grid d w x) (le : w ≤ b) : Grid d b x := by
  obtain ⟨n,a,e⟩ := g
  exact ⟨n,Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) le),e⟩

theorem Grid.plus (gx : Grid d w x) (gy : Grid d w y) : Grid d (w+1) (x+y) := by
  obtain ⟨n,a,e⟩ := gx
  obtain ⟨m,h,k⟩ := gy
  exact ⟨n+m, by rw [Nat.pow_succ]; omega,
    by rw [Rat.add_mul,e,k,Rat.natCast_add]⟩

theorem Grid.join (gx : Grid d w x) (gy : Grid d w y) : Grid d w (max x y) := by
  rw [Rat.max_def]; split <;> assumption

theorem Grid.scale (g : Grid d w x) (k : c < 2^b) :
    Grid (d*c) (w+b) x := by
  obtain ⟨n,a,e⟩ := g
  exact ⟨n*c,by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt a k,
    by rw [Rat.natCast_mul,← Rat.mul_assoc,e,Rat.natCast_mul]⟩

theorem Grid.ratio (g : Grid d w x) (p : 1 ≤ y) :
    Grid (d*y.num.natAbs) (w+bits y) (x/y) := by
  obtain ⟨n,a,e⟩ := g
  have hy := num_eq (show 0 ≤ y by grind)
  have hz := Rat.div_mul_cancel (a:=x) (b:=y) (by grind)
  have k := enc y.den
  have up : digits y.den ≤ bits y := by unfold bits; omega
  refine ⟨n*y.den, ?_, ?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt a (Nat.lt_of_lt_of_le k
      (Nat.pow_le_pow_right (by decide) up))
  · rw [Rat.natCast_mul,← hy,Rat.natCast_mul]
    calc
      _ = (x/y*y)*(d:Rat)*y.den := by grind
      _ = _ := by rw [hz,e]

theorem den_size (l : List Rat) : 0 < denProd l ∧ denProd l < 2^space l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [denProd,space,Nat.pow_add]
    have up : digits a.den ≤ bits a := by unfold bits; omega
    exact ⟨Nat.mul_pos a.den_pos ih.1,Nat.mul_lt_mul_of_lt_of_lt
      (Nat.lt_of_lt_of_le (enc _) (Nat.pow_le_pow_right (by decide) up)) ih.2⟩

theorem input_grid {l : List Rat} (h : x ∈ l) (hx : 0 ≤ x) :
    Grid (denProd l) (space l) x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [denProd,space]
    rcases List.mem_cons.mp h with e|e
    · subst a
      have up : digits x.num.natAbs ≤ bits x := by unfold bits; omega
      have g : Grid x.den (digits x.num.natAbs) x := ⟨_,enc _,num_eq hx⟩
      exact (g.scale (den_size l).2).widen (by omega)
    · rw [Nat.mul_comm,Nat.add_comm]
      exact ((ih e).scale (enc a.den)).widen (by unfold bits; omega)

variable {a b' : Job} {ρ : Rat} {s : State} {F : Planner}

theorem distance_grid (M : Calendar A) (ha : a ∈ depot :: A) (hb : b' ∈ depot :: A) :
    Grid (denProd (fields A)) (space (fields A)) (dist a b') := by
  have ordered : ∀ x ∈ depot :: A, ∀ y ∈ depot :: A, x.id < y.id →
      Grid (denProd (fields A)) (space (fields A)) (dist x y) := by
    intro x hx y hy lt
    obtain ⟨w,read,eq,_⟩ := read_row M.rows hy lt
    have yA : y ∈ A := by
      rcases List.mem_cons.mp hy with e|e
      · subst y; simp [depot] at lt
      · exact e
    exact input_grid (List.mem_flatMap.mpr
      ⟨y,yA,List.mem_cons.mpr (.inr (eq.symm ▸ List.mem_of_getElem? read))⟩) (M.valid _ hx _ hy)
  by_cases e : a.id = b'.id
  · rw [show dist a b' = 0 by simp [dist,e]]; exact Grid.zero _ _
  by_cases lt : a.id < b'.id
  · exact ordered _ ha _ hb lt
  · rw [symm]; exact ordered _ hb _ ha (by omega)

theorem walk_grid (M : Calendar A) (ha : a ∈ depot :: A) (sub : B ⊆ A) :
    Grid (denProd (fields A)) (space (fields A)+B.length) (walk a B) := by
  induction B generalizing a with
  | nil => exact distance_grid M ha (by simp)
  | cons x l ih =>
    obtain ⟨hx,sb⟩ := List.cons_subset.mp sub
    have mem : x ∈ depot :: A := List.mem_cons.mpr (.inr hx)
    rw [walk,List.length_cons,←Nat.add_assoc]
    exact ((distance_grid M ha mem).widen (by omega)).plus (ih mem sb)

def denom (A : List Job) (ρ : Rat) := denProd (fields A) * ρ.num.natAbs
def base (A : List Job) (ρ : Rat) := space (fields A) + A.length + bits ρ

theorem denom_ok (A : List Job) (p : 1 ≤ ρ) :
    0 < denom A ρ ∧ denom A ρ < 2^base A ρ := by
  have h := den_size (fields A)
  have hp : 0 < ρ.num.natAbs := by
    have hn : ρ.num ≠ 0 := by rw [Ne,Rat.num_eq_zero]; grind
    omega
  have up : digits ρ.num.natAbs ≤ bits ρ := by unfold bits; omega
  unfold denom base
  rw [Nat.pow_add]
  exact ⟨Nat.mul_pos h.1 hp, Nat.mul_lt_mul_of_lt_of_lt
    (Nat.lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_of_lt_of_le (enc _) (Nat.pow_le_pow_right (by decide) up))⟩

theorem convert (g : Grid (denProd (fields A)) w x)
    (up : w ≤ space (fields A)+A.length) :
    Grid (denom A ρ) (base A ρ) x := by
  unfold denom base
  exact (g.scale (enc _)).widen (by unfold bits; omega)

def Clocks (A : List Job) (ρ : Rat) (w : Nat) (s : State) :=
  Grid (denom A ρ) w s.home ∧ Grid (denom A ρ) w s.last ∧
    ∀ f ∈ s.log, Grid (denom A ρ) w f.start ∧ Grid (denom A ρ) w f.finish

theorem Clocks.widen (h : Clocks A ρ w s) (u : w ≤ b) : Clocks A ρ b s :=
  ⟨h.1.widen u,h.2.1.widen u,fun f hf =>
    ⟨(h.2.2 f hf).1.widen u,(h.2.2 f hf).2.widen u⟩⟩

theorem Clocks.add (h : Clocks A ρ w s) (u : base A ρ ≤ w)
    (M : Calendar A) (ha : a ∈ A) : Clocks A ρ w (UnknownLocations.add s a) := by
  have ht := input_grid (l:=fields A)
    (List.mem_flatMap.mpr ⟨a,ha,by simp⟩) (M.origin _ ha)
  exact ⟨h.1,h.2.1.join ((convert ht (by omega)).widen u),h.2.2⟩

theorem Clocks.book (h : Clocks A ρ w s) (u : base A ρ ≤ w)
    (M : Calendar A) (p : 1 ≤ ρ) (S : Static ρ F A) (sl : s.pending.Sublist A) :
    Clocks A ρ (w+1) (UnknownLocations.book ρ F s) := by
  have pm := S.perm s.pending sl.subset (M.rows.ids.2.sublist sl)
  have cap := Nat.le_trans (Nat.le_of_eq pm.length_eq) sl.length_le
  have wg := walk_grid M (List.mem_cons_self ..) (pm.subset.trans sl.subset)
  have dg : Grid (denom A ρ) w (walk depot (F s.pending) / ρ) := by
    unfold denom
    unfold base at u
    exact (wg.ratio p).widen (by omega)
  have g : Grid (denom A ρ) w (alarm ρ F s) := h.2.1.join (h.1.join dg)
  have e : Grid (denom A ρ) (w+1) (next ρ F s).finish :=
    g.plus ((convert wg (by omega)).widen u)
  refine ⟨e,g.widen (by omega),?_⟩
  intro f hf
  change f ∈ s.log ++ [next ρ F s] at hf
  rcases List.mem_append.mp hf with m|m
  · exact (h.widen (Nat.le_succ _)).2.2 f m
  · have eq := List.mem_singleton.mp m
    subst f
    exact ⟨g.widen (by omega),e⟩

theorem clock_fold (M : Calendar A) (p : 1 ≤ ρ) (S : Static ρ F A)
    (sl : (s.pending ++ B).Sublist A) (h : Clocks A ρ w s) (u : base A ρ ≤ w) :
    Clocks A ρ (w+B.length+1) (settle ρ F (B.foldl (step ρ F) s)) := by
  induction B generalizing w s with
  | nil =>
    simp only [List.foldl_nil,settle,List.length_nil,Nat.add_zero]
    by_cases e : s.pending = []
    · simpa [e] using h.widen (Nat.le_succ _)
    · simpa [e] using h.book u M p S (by simpa using sl)
  | cons a l ih =>
    have right := (List.sublist_append_right _ _).trans sl
    have ha := right.subset (List.mem_cons_self ..)
    rw [List.length_cons, show w + (l.length+1) + 1 = w + 1 + l.length + 1 by omega,
        List.foldl_cons]
    unfold step
    split
    · have hh := h.book u M p S ((List.sublist_append_left _ _).trans sl)
      apply ih _ (hh.add (by omega) M ha) (by omega)
      simpa [add,book] using right
    · apply ih _ ((h.add u M ha).widen (Nat.le_succ _)) (by omega)
      simpa [add] using sl

theorem clock_width (M : Calendar A) (p : 1 ≤ ρ) (S : Static ρ F A) :
    Clocks A ρ (base A ρ+A.length+1) (run ρ F A) := by
  have h : Clocks A ρ (base A ρ) init :=
    ⟨Grid.zero _ _,Grid.zero _ _,by simp [init]⟩
  exact clock_fold M p S (by simp [init]) h (by omega)
theorem stamp_width (M : Calendar A) (ha : a ∈ depot :: A)
    (sub : B ⊆ A) (g : Grid (denom A ρ) w x) (u : base A ρ ≤ w) :
    ∀ v ∈ drive a x B, Grid (denom A ρ) (w+B.length) v.stamp := by
  induction B generalizing a x w with
  | nil => simp [drive]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.cons_subset.mp sub
    have jmem : j ∈ depot :: A := List.mem_cons.mpr (.inr hj)
    have z := g.plus ((convert (distance_grid M ha jmem) (by omega)).widen u)
    intro v hv
    rw [drive] at hv
    rcases List.mem_cons.mp hv with e|e
    · subst v; exact z.widen (by simp)
    · have := ih jmem hl z (by omega) v e
      exact this.widen (by simp; omega)

def dataBits (A : List Job) (ρ : Rat) := space (fields A) + A.length + bits ρ

theorem service_width (M : Calendar A) (p : 1 ≤ ρ) (S : Static ρ F A) :
    ∀ v ∈ records (run ρ F A).log,
      Grid (denom A ρ) (3*dataBits A ρ+1) v.stamp := by
  intro v hv
  obtain ⟨f,hf,visit⟩ := List.mem_flatMap.mp hv
  have pm := (closed M p S).2.1
  rw [record_all] at pm
  have sl : f.order ⊆ (run ρ F A).log.flatMap Trip.order :=
    fun _ h => List.mem_flatMap.mpr ⟨_,hf,h⟩
  have nd : f.order.Nodup := by
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hf
    have := pm.nodup_iff.mpr M.rows.ids.2
    rw [e,List.flatMap_append,List.flatMap_cons] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
  have len := nd.length_le_of_subset (sl.trans pm.subset)
  have c := ((clock_width M p S).2.2 _ hf).1
  have z := stamp_width M (List.mem_cons_self ..) (sl.trans pm.subset) c (by omega) v visit
  exact z.widen (by unfold dataBits base; omega)

theorem static_width {f : Solver} (p : 1 ≤ ρ) (fok : Plain ρ f) (M : Calendar A) :
    0 < denom A ρ ∧ denom A ρ < 2^dataBits A ρ ∧
    Clocks A ρ (dataBits A ρ+A.length+1) (strategy ρ f A) ∧
    ∀ v ∈ records (strategy ρ f A).log,
      Grid (denom A ρ) (3*dataBits A ρ+1) v.stamp := by
  have s := guard_spec M p (lift_circle M p fok)
  exact ⟨(denom_ok A p).1,(denom_ok A p).2,clock_width M p s,service_width M p s⟩
#print axioms static_width
end UnknownLocations
