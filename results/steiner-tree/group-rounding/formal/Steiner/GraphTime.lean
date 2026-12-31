import Steiner.Lists
import Steiner.Sizes
import Steiner.ClientTrees

/-! Uniform access to edge endpoints and prices. Both operations must be
computable in every environment obtained by a polynomial substitution. -/
namespace KSum.BT

structure GraphData (Γ : Scope) {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    (G : ∀ i, Network (V i) (E i)) (c : ∀ i, E i → ℚ) : Prop where
  ends : ∀ {Δ : Scope} (u : Sub Δ Γ) (e : ∀ i, E (u i)), Fast Δ e →
    Fast Δ (fun i => (G (u i)).ends (e i))
  price : ∀ {Δ : Scope} (u : Sub Δ Γ) (e : ∀ i, E (u i)), Fast Δ e →
    Fast Δ (fun i => c (u i) (e i))

variable {Γ Δ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {e : ∀ i, E i} {es : ∀ i, List (E i)} {f : ∀ i, V i}

namespace GraphData

theorem via (h : GraphData Γ G c) (u : Sub Δ Γ) :
    GraphData Δ (fun i => G (u i)) (fun i => c (u i)) :=
  ⟨fun v d hd => h.ends (u.comp v) d hd, fun v d hd => h.price (u.comp v) d hd⟩

theorem getEnds (h : GraphData Γ G c) (he : Fast Γ e) :
    Fast Γ (fun i => (G i).ends (e i)) := h.ends (Sub.ident Γ) e he

theorem getPrice (h : GraphData Γ G c) (he : Fast Γ e) :
    Fast Γ (fun i => c i (e i)) := h.price (Sub.ident Γ) e he

theorem endsBound (h : GraphData Γ G c) (hs : Fast Γ es) :
    ∃ m, Small Γ m ∧ ∀ i, ∀ a ∈ es i, size ((G i).ends a) ≤ m i :=
  hs.pointwiseSize (fun i => (G i).ends) (fun u d hd _ => h.ends u d hd)

theorem priceBound (h : GraphData Γ G c) (hs : Fast Γ es) :
    ∃ m, Small Γ m ∧ ∀ i, ∀ a ∈ es i, size (c i a) ≤ m i :=
  hs.pointwiseSize c (fun u d hd _ => h.price u d hd)

/-- Give a zero price to a network whose only role is connectivity. -/
theorem zero (G : ∀ i, Network (V i) (E i))
    (he : ∀ {Δ : Scope} (u : Sub Δ Γ) (e : ∀ i, E (u i)), Fast Δ e →
      Fast Δ (fun i => (G (u i)).ends (e i))) :
    GraphData Γ G (fun _ _ => 0) :=
  ⟨he,fun _ _ _ => Fast.const 0⟩

theorem pairs (w : ∀ i, V i × V i → ℚ)
    (hw : ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, V (u i) × V (u i)), Fast Δ a →
      Fast Δ (fun i => w (u i) (a i))) :
    GraphData Γ (fun i => KSum.pairs (V i)) w := ⟨fun _ _ ha => ha,hw⟩

theorem pairsZero (Γ : Scope) (V : Γ.I → Type) [∀ i, Enc (V i)] :
    GraphData Γ (fun i => KSum.pairs (V i)) (fun _ _ => 0) :=
  zero _ (fun _ _ h => h)

theorem aux (h : GraphData Γ G c) (hf : Fast Γ f) :
    GraphData Γ (fun i => Facility.Menu.aux (G i) (f i))
      (fun i => Facility.Menu.weight (c i)) := by
  constructor
  · intro Δ u a ha
    apply ha.optionCases
    · intro Θ v hn
      apply (((hf.via u).via v).some.pair (Fast.none (A := fun i => V (u (v i))))).congr
      intro i
      rw [hn i]
      rfl
    · intro Θ v b hb he
      have hp := h.ends (u.comp v) b hb
      apply (hp.fst.some.pair hp.snd.some).congr
      intro i
      rw [he i]
      rfl
  · intro Δ u a ha
    apply ha.optionCases
    · intro Θ v hn
      apply (Fast.const (0 : ℚ)).congr
      intro i
      rw [hn i]
      rfl
    · intro Θ v b hb he
      apply (h.price (u.comp v) b hb).congr
      intro i
      rw [he i]
      rfl

end GraphData

theorem Fast.auxEdges (hs : Fast Γ es) : Fast Γ (fun i => Facility.Menu.edgeList (es i)) :=
  Fast.none.cons (hs.map (fun _ => Option.some) (fun _ _ hx _ => hx.some))

end KSum.BT

/-!
# Compiling component labels and Kruskal scans

The executable scan visits its list from the tail. Every result on a suffix
is a sublist of that suffix. Component names in a merger instruction are
copied from actual endpoints and never grow when mergers are repeated.
-/
namespace KSum.BT
namespace GraphScan
variable {V E : Type} [DecidableEq V] [Enc V]

theorem label_width (l : List (V × V)) (x : V) (n : ℕ)
    (hx : size x ≤ n) (hl : ∀ a ∈ l, size a.1 ≤ n) :
    size (Kruskal.label l x) ≤ n := by
  induction l with
  | nil => exact hx
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    rw [Kruskal.label]
    split
    · exact hl _ List.mem_cons_self
    · exact ih fun a ha => hl a (List.mem_cons_of_mem _ ha)

omit [Enc V] in
theorem mergers_length (G : Network V E) (l : List E) :
    (Kruskal.mergers G l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Kruskal.mergers,ih]

theorem endpoints (G : Network V E) (l : List E) (n : ℕ)
    (he : ∀ e ∈ l, size (G.ends e) ≤ n) :
    ∀ a ∈ Kruskal.mergers G l, size a.1 ≤ n ∧ size a.2 ≤ n := by
  induction l with
  | nil => simp [Kruskal.mergers]
  | cons e l ih =>
    have ht := ih fun j hj => he j (List.mem_cons_of_mem _ hj)
    have hu : ∀ a ∈ Kruskal.mergers G l, size a.1 ≤ n := fun a ha => (ht a ha).1
    have hd : 2 + size (G.ends e).1 + size (G.ends e).2 ≤ n := he e List.mem_cons_self
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨label_width _ _ _ (by omega) hu,label_width _ _ _ (by omega) hu⟩
    · exact ht a ha

omit [Enc V] in
theorem scan_sublist [DecidableEq E] (G : Network V E) (k : ℕ) (B l : List E) :
    (Kruskal.scan G k B l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons e l ih =>
    rw [Kruskal.scan]
    split
    · exact ih.cons_cons _
    · exact ih.cons _
end GraphScan

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {l : ∀ i, List (V i × V i)} {es B : ∀ i, List (E i)} {x y : ∀ i, V i}
    {k : Γ.I → ℕ}

theorem Fast.label (hl : Fast Γ l) (hx : Fast Γ x) :
    Fast Γ (fun i => Kruskal.label (l i) (x i)) := by
  let f := fun (i : Γ.I) (a : V i × V i) (v : V i) => if v = a.2 then a.1 else v
  have eq (i : Γ.I) (s : List (V i × V i)) : s.foldr (f i) (x i) = Kruskal.label s (x i) := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      obtain ⟨u,v⟩ := a
      rw [List.foldr_cons,ih,Kruskal.label]
  have cap : SuffixBound Γ l x f := by
    refine ⟨_, hx.space.add hl.space, ?_⟩
    intro i s hs
    rw [eq]
    refine GraphScan.label_width _ _ _ (Nat.le_add_right ..) ?_
    intro a ha
    have h : 2 + size a.1 + size a.2 ≤ size (l i) := size_mem (hs.subset ha)
    omega
  apply (hl.foldr hx f cap ?_).congr (fun i => eq i _)
  intro Δ u a v ha hv _ _
  exact Fast.ite (hv.eq ha.snd) ha.fst hv

namespace GraphData

theorem mergers (h : GraphData Γ G c) (he : Fast Γ es) :
    Fast Γ (fun i => Kruskal.mergers (G i) (es i)) := by
  let f := fun (i : Γ.I) (e : E i) (m : List (V i × V i)) =>
    (Kruskal.label m ((G i).ends e).1,Kruskal.label m ((G i).ends e).2) :: m
  have eq (i : Γ.I) (s : List (E i)) : s.foldr (f i) [] = Kruskal.mergers (G i) s := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.foldr_cons,ih,Kruskal.mergers]
  obtain ⟨m,hm,hb⟩ := h.endsBound he
  have cap : Fast.SuffixBound Γ es (fun _ => []) f := by
    refine ⟨_, (he.listLength.mul ((Poly.const 2).add (((Poly.const 2).add hm).add hm))).plus 2, ?_⟩
    intro i s hs
    rw [eq]
    apply (size_list _ (2 + m i + m i) ?_).trans
    · rw [GraphScan.mergers_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.length_le) _
    · intro a ha
      obtain ⟨hx,hy⟩ := GraphScan.endpoints (G i) s (m i)
        (fun e he => hb i e (hs.subset he)) a ha
      exact Nat.add_le_add (Nat.add_le_add_left hx _) hy
  apply (he.foldr Fast.nil f cap ?_).congr (fun i => eq i _)
  intro Δ u e r hd hr _ _
  have hend := h.ends u e hd
  exact ((hr.label hend.fst).pair (hr.label hend.snd)).cons hr

theorem labelEq (h : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i => decide (Kruskal.label (Kruskal.mergers (G i) (es i)) (x i) =
      Kruskal.label (Kruskal.mergers (G i) (es i)) (y i))) :=
  ((h.mergers he).label hx).eq ((h.mergers he).label hy)

variable [∀ i, DecidableEq (E i)]

theorem scan (h : GraphData Γ G c) (hk : Fast Γ k) (hB : Fast Γ B) (he : Fast Γ es) :
    Fast Γ (fun i => Kruskal.scan (G i) (k i) (B i) (es i)) := by
  let f := fun (i : Γ.I) (j : E i) (R : List (E i)) =>
    let F := R ++ B i
    let m := Kruskal.mergers (G i) F
    if F.toFinset.card < k i ∧
        Kruskal.label m ((G i).ends j).1 ≠ Kruskal.label m ((G i).ends j).2 then j :: R else R
  have eq (i : Γ.I) (s : List (E i)) :
      s.foldr (f i) [] = Kruskal.scan (G i) (k i) (B i) s := by
    induction s with
    | nil => rfl
    | cons j s ih => rw [List.foldr_cons,ih,Kruskal.scan]
  have cap : Fast.SuffixBound Γ es (fun _ => []) f := by
    refine ⟨_, he.space, ?_⟩
    intro i s hs
    rw [eq]
    exact (size_sublist (GraphScan.scan_sublist _ _ _ _)).trans (size_suffix hs)
  apply (he.foldr Fast.nil f cap ?_).congr (fun i => eq i _)
  intro Δ u j r hj hr _ _
  have hF := hr.append (hB.via u)
  have hcard : Fast Δ (fun i => (r i ++ B (u i)).toFinset.card) := by
    apply hF.dedup.length.congr
    intro i
    simpa using (List.toFinset_card_of_nodup (List.nodup_dedup (r i ++ B (u i)))).symm
  have hend := h.ends u j hj
  have hsep := ((h.via u).labelEq hF hend.fst hend.snd).decideNot
  exact Fast.ite ((hcard.nlt (hk.via u)).decideAnd hsep) (hj.cons hr) hr

end GraphData
end KSum.BT

/-! One relaxation pass over an explicit table of price-path records.
The fold for a best row preserves the tie-breaking of Distance.best. -/
namespace KSum.BT
open Distance

namespace GraphSearch
variable {V E : Type} [DecidableEq V]

def prefer (p : Quote E) : Option (Quote E) → Option (Quote E)
  | none => some p
  | some q => if p.1 ≤ q.1 then some p else some q

def select (x : V) (a : V × Quote E) (o : Option (Quote E)) :=
  if x = a.1 then prefer a.2 o else o

theorem select_cases (x : V) (a : V × Quote E) (o : Option (Quote E)) :
    select x a o = some a.2 ∨ select x a o = o := by
  rw [select]
  split
  · cases o with
    | none => exact Or.inl rfl
    | some p => rw [prefer]; split <;> simp
  · exact Or.inr rfl

theorem fold_best (x : V) (s : Rows V E) :
    s.foldr (select x) none = best x s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨u,p⟩ := a
    rw [List.foldr_cons,ih,best,select]
    cases best x s <;> rfl

theorem best_size [Enc V] [Enc E] (x : V) (s : Rows V E) :
    size (s.foldr (select x) none) ≤ 4 + size s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.foldr_cons,size_cons]
    have hpair : size a = 2 + size a.1 + size a.2 := rfl
    rcases select_cases x a (s.foldr (select x) none) with h | h
    · rw [h,size_some]
      omega
    · rw [h]
      omega

end GraphSearch

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {es : ∀ i, List (E i)} {x : ∀ i, V i} {rows : ∀ i, Rows (V i) (E i)}
    {a : ∀ i, E i × V i × V i}

theorem GraphData.arcs (h : GraphData Γ G c) (hs : Fast Γ es) :
    Fast Γ (fun i => Distance.arcs (G i) (es i)) := by
  let f := fun (i : Γ.I) (e : E i) =>
    [(e,(G i).ends e),(e,((G i).ends e).2,((G i).ends e).1)]
  have eq (i : Γ.I) (s : List (E i)) : s.flatMap (f i) = Distance.arcs (G i) s := by
    induction s with
    | nil => rfl
    | cons e s ih => rw [List.flatMap_cons,ih]; rfl
  apply (hs.flatMap f ?_).congr (fun i => eq i _)
  intro Δ u e he _
  have ht := h.ends u e he
  exact (he.pair ht).cons (he.pair (ht.snd.pair ht.fst)).singleton

variable [∀ i, DecidableEq (V i)]

theorem Fast.distanceBest (hx : Fast Γ x) (hr : Fast Γ rows) :
    Fast Γ (fun i => Distance.best (x i) (rows i)) := by
  let f := fun (i : Γ.I) => GraphSearch.select (E := E i) (x i)
  have cap : SuffixBound Γ rows (fun _ => Option.none) f := by
    refine ⟨_, (Poly.const 4).add hr.space, ?_⟩
    intro i s hs
    exact (GraphSearch.best_size _ s).trans (Nat.add_le_add_left (size_suffix hs) _)
  apply (hr.foldr Fast.none f cap ?_).congr (fun _ => GraphSearch.fold_best _ _)
  intro Δ u a o ha ho _ _
  have ht : Fast Δ (fun i => GraphSearch.prefer (a i).2 (o i)) := by
    apply ho.optionCases
    · intro Θ v hn
      exact (ha.snd.via v).some.congr (fun i => by rw [hn i]; rfl)
    · intro Θ v p hp he
      have hq := ha.snd.via v
      apply (Fast.ite (hq.fst.qle hp.fst) hq.some hp.some).congr
      intro i
      rw [he i]
      rfl
  exact Fast.ite ((hx.via u).eq ha.fst) ht ho

namespace GraphData

theorem extend (h : GraphData Γ G c) (hr : Fast Γ rows) (ha : Fast Γ a) :
    Fast Γ (fun i => Distance.extend (c i) (rows i) (a i)) := by
  apply (ha.snd.fst.distanceBest hr).optionMap
    (fun i p => ((a i).2.2, p.1 + c i (a i).1,(a i).1 :: p.2))
  intro Δ u p hp _
  exact (ha.snd.snd.via u).pair
    ((hp.fst.qadd (h.price u _ (ha.fst.via u))).pair ((ha.fst.via u).cons hp.snd))

theorem relax (h : GraphData Γ G c) (hs : Fast Γ es) (hr : Fast Γ rows) :
    Fast Γ (fun i => rows i ++
      (Distance.arcs (G i) (es i)).filterMap (Distance.extend (c i) (rows i))) :=
  hr.append ((h.arcs hs).filterMap (fun i => Distance.extend (c i) (rows i))
    (fun u _ ha _ => (h.via u).extend (hr.via u) ha))

end GraphData
end KSum.BT

/-!
# Exact finite graph operations via the binary-code calculus

Every shortest-path pass extends the previous frozen table. The compiler
gets a bound on all reachable tables from the number of passes and from
the encoded data of the listed edges. Its step reads and constructs the
actual offers, including their complete ordered paths.
-/
namespace KSum.BT

namespace GraphSearch
open Distance BitSizes

variable {V E : Type} [Enc V] [Enc E] [DecidableEq V]
    {G : Network V E} {es : List E} {c : E → ℚ} {x y : V}
    {n j U B : ℕ} {q : Quote E}

omit [Enc E] in
theorem vertex_size (hu : ∀ e ∈ es, size (G.ends e) ≤ U)
    (hr : (y,q) ∈ Distance.table G es c x j) : size y ≤ size x + U := by
  obtain ⟨d,path⟩ := q
  obtain ⟨hw,hs,_,_⟩ := table_spec hr
  dsimp only at hw hs
  cases hw with
  | start => exact Nat.le_add_right ..
  | @step u v l e _ hedge =>
    have hb := hu e (hs List.mem_cons_self)
    rcases hedge with h | h <;> rw [h,size_pair] at hb <;> omega

def quoteBound (n A B : ℕ) := 2 + sumBound n B + (n * (2 + A) + 2)

def tableBound (n m X A U B : ℕ) :=
  (1 + 2*m*n) * (2 + (2 + (X + U) + quoteBound n A B)) + 2

theorem table_size (hu : ∀ e ∈ es, size (G.ends e) ≤ U)
    (hc : ∀ e ∈ es, size (c e) ≤ B) (hj : j ≤ n) (x : V) :
    size (Distance.table G es c x j) ≤ tableBound n es.length (size x) (size es) U B := by
  let w := 2 + (size x + U) + quoteBound n (size es) B
  apply (size_list _ w ?_).trans
  · have hl := (table_length G es c x j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) 1)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 2
  · rintro ⟨y,p⟩ hr
    have hv := vertex_size hu hr
    have hq := distance_quote (fun _ he => size_mem he) hc hr
    have h₁ := sumBound_mono (B := B) hj
    have h₂ := Nat.mul_le_mul_right (2+size es) hj
    rw [size_pair]
    unfold w quoteBound
    omega

theorem tableBound_poly {I : Type} {base n m X A U B : I → ℕ}
    (sn : Poly base n) (sm : Poly base m) (sx : Poly base X) (sa : Poly base A)
    (su : Poly base U) (sb : Poly base B) :
    Poly base (fun i => tableBound (n i) (m i) (X i) (A i) (U i) (B i)) := by
  have sq : Poly base (fun i => quoteBound (n i) (A i) (B i)) :=
    ((Poly.const 2).add (sumBound_poly sn sb)).add ((sn.mul ((Poly.const 2).add sa)).plus 2)
  exact (((Poly.const 1).add ((sm.scale 2).mul sn)).mul
    ((Poly.const 2).add (((Poly.const 2).add (sx.add su)).add sq))).plus 2

end GraphSearch

namespace GraphData
variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {es : ∀ i, List (E i)} {x y : ∀ i, V i} {n : Γ.I → ℕ}

theorem table (h : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x)
    (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => Distance.table (G i) (es i) (c i) (x i) (n i)) := by
  let z := fun (i : Γ.I) => Distance.table (G i) (es i) (c i) (x i)
  have start : Fast Γ (fun i => z i 0) :=
    (hx.pair ((Fast.const (0 : ℚ)).pair (Fast.nil (A := E)))).singleton
  have space : Fast.IterBound Γ n z := by
    obtain ⟨u,su,hu⟩ := h.endsBound he
    obtain ⟨b,sb,hb⟩ := h.priceBound he
    refine ⟨_,GraphSearch.tableBound_poly sn he.listLength hx.space he.space su sb,?_⟩
    intro i j hj
    exact GraphSearch.table_size (hu i) (hb i) hj (x i)
  apply hn.iter sn z start space
  intro Δ u j _ _ hr
  exact (h.via u).relax (he.via u) hr

theorem shortest (h : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i => Distance.shortest (G i) (es i) (c i) (x i) (y i)) :=
  hy.distanceBest (h.table he hx he.length he.listLength)

theorem distance (h : GraphData Γ G c) (he : Fast Γ es) (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i => Distance.distance (G i) (es i) (c i) (x i) (y i)) :=
  (h.shortest he hx hy).optionMap (fun _ => Prod.fst) (fun _ _ hp _ => hp.fst)

end GraphData
end KSum.BT
