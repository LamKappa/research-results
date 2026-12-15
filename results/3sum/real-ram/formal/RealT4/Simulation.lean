import RealT4.Execution

/-! Refinement of the pointer interpreter by RAM execution. Append-only
growth lets a word bound on the final store certify every intermediate
store. The induction also checks the temporary addresses and indices. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

variable {M i j p t k : ℕ} {H J : Heap} {a b c : Block} {o : Out}

theorem Fits.links (s : Fits M H) (h : p < H.next) :
    first H p < H.next ∧ second H p < H.next := by
  have l := s.sound _ h
  unfold first second
  cases e : H.mem p <;> rw [e] at l <;> simp only [Cell.legal] at l ⊢ <;> omega

theorem Fits.index (s : Fits M H) (h : p < H.next) : valN H p ≤ M := by
  have l := s.sound _ h
  unfold valN
  cases e : H.mem p <;> rw [e] at l <;> simp only [Cell.legal] at l ⊢ <;> omega

theorem act_shape (op : Op) (H : Heap) (i j : ℕ) :
    Ext H (act op H i j).heap 1 ∧ (act op H i j).cost = 1 := by
  cases op <;> simp only [act,fstP,sndP,childP,headP,tailP,getP,isNilP,pairP,tipP]
  all_goals try split
  all_goals first | exact ⟨Ext.same _ _,rfl⟩ | exact ⟨Ext.push _ _,rfl⟩

theorem issue (op : Op) (hi : i < H.next) (hj : j < H.next)
    (z : Fits M (act op H i j).heap) : Issue M op H i j := by
  have s := z.prev (act_shape op H i j).1
  refine ⟨s,hi,hj,z,?_⟩
  have l := s.sound i hi
  obtain ⟨h₁,h₂⟩ := s.links hi
  cases op <;> simp only [act,fstP,sndP,childP,headP,tailP,getP,isNilP,pairP,tipP]
  all_goals
    first
    | exact hi
    | exact h₁
    | exact h₂
    | exact Nat.lt_succ_self _
    | split <;> simp_all only [Cell.legal,emit,Heap.push,hold] <;> first | omega | split <;> omega

/-- The induction conclusion is uniform over the hardware word bound.
The forward counter guard for a prefix of a loop is discharged at entry. -/
structure Sim (task : Task) (H : Heap) (p : ℕ) (o : Out) (need : ℕ := 0) : Prop where
  grow : Ext H o.heap o.cost
  run : ∀ {M}, p < H.next → Fits M o.heap → need ≤ M →
    o.ptr < o.heap.next ∧ ∃ t d, Steps M task H p o.heap o.ptr t d ∧ t ≤ 512*o.cost

abbrev Models (a : Block) := ∀ H p, Sim (.go a) H p (interp a H p)

theorem Sim.use {a : Block} (s : Sim (.go a) H p o)
    (h : p < H.next) (z : Fits M o.heap) :
    o.ptr < o.heap.next ∧ ∃ t d, Steps M (.go a) H p o.heap o.ptr t d ∧ t ≤ 512*o.cost :=
  s.run h z (Nat.zero_le _)

theorem single (op : Op) : Models (.atom op) := by
  intro H p
  obtain ⟨g,e⟩ := act_shape op H p p
  rw [interp]
  refine ⟨by rw [e];exact g,fun h z _ => ?_⟩
  have ok := issue op h h z
  exact ⟨ok.result,_,_,.atom ok,by rw [e];decide⟩

theorem unary (op : Op) (ha : Models a) : Models (.one op a) := by
  intro H p
  let u := interp a H p
  have f := ha H p
  obtain ⟨g,e⟩ := act_shape op u.heap u.ptr u.ptr
  change Sim _ H p (pay u.cost (act op u.heap u.ptr u.ptr))
  refine ⟨f.grow.join g (by simp only [pay,e,u,le_refl]),fun h z _ => ?_⟩
  obtain ⟨i,t,d,r,l⟩ := f.use h (z.prev g)
  have ok := issue op i i z
  refine ⟨ok.result,_,_,.one r ok,?_⟩
  simp only [pay,e,u,alu,localTime] at *
  omega

theorem binary (op : Op) (ha : Models a) (hb : Models b) : Models (.two op a b) := by
  intro H p
  let u := interp a H p
  let v := interp b u.heap p
  have f := ha H p
  have g := hb u.heap p
  obtain ⟨w,e⟩ := act_shape op v.heap u.ptr v.ptr
  change Sim _ H p (pay (u.cost+v.cost) (act op v.heap u.ptr v.ptr))
  refine ⟨(f.grow.join g.grow le_rfl).join w (by simp only [pay,e,v,u,le_refl]),fun h z _ => ?_⟩
  have zv := z.prev w
  obtain ⟨i,t,d,r,l⟩ := f.use h (zv.prev g.grow)
  obtain ⟨j,t',d',r',l'⟩ := g.use (h.trans_le f.grow.1) zv
  have ok := issue op (i.trans_le g.grow.1) j z
  refine ⟨ok.result,_,_,.two r r' ok,?_⟩
  simp only [pay,e,v,u,alu,localTime] at *
  omega

theorem sequence (ha : Models a) (hb : Models b) : Models (.thenDo a b) := by
  intro H p
  let u := interp a H p
  let v := interp b u.heap u.ptr
  have f := ha H p
  have g := hb u.heap u.ptr
  change Sim _ H p (pay (u.cost+1) v)
  refine ⟨f.grow.join g.grow (by change u.cost+v.cost ≤ u.cost+1+v.cost; omega),
    fun h z _ => ?_⟩
  obtain ⟨i,t,d,r,l⟩ := f.use h (z.prev g.grow)
  obtain ⟨j,t',d',r',l'⟩ := g.use i z
  refine ⟨j,_,_,.thenDo r r',?_⟩
  change t + t' + forward ≤ 512*(u.cost+1+v.cost)
  change t ≤ 512*u.cost at l
  change t' ≤ 512*v.cost at l'
  unfold forward localTime
  omega

theorem pairing (ha : Models a) (hb : Models b) : Models (.keep a b) := by
  intro H p
  let u := interp a H p
  let w := pairP u.heap p u.ptr
  let v := interp b w.heap w.ptr
  have f := ha H p
  have g := hb w.heap w.ptr
  have e : Ext u.heap w.heap 1 := Ext.push _ _
  change Sim _ H p (pay (u.cost+1) v)
  refine ⟨(f.grow.join e le_rfl).join g.grow le_rfl,fun h z _ => ?_⟩
  obtain ⟨i,t,d,r,l⟩ := f.use h ((z.prev g.grow).prev e)
  obtain ⟨j,t',d',r',l'⟩ := g.use (Nat.lt_succ_self _) z
  refine ⟨j,_,_,.keep r r',?_⟩
  change t + t' + retain ≤ 512*(u.cost+1+v.cost)
  change t ≤ 512*u.cost at l
  change t' ≤ 512*v.cost at l'
  unfold retain localTime
  omega

theorem conditional (hc : Models c) (ha : Models a) (hb : Models b) :
    Models (.test c a b) := by
  intro H p
  let u := interp c H p
  let w := if valB u.heap u.ptr then a else b
  let v := interp w u.heap p
  have f := hc H p
  have hw : Models w := by unfold w; split <;> assumption
  have g := hw u.heap p
  have eq : interp (.test c a b) H p = pay (u.cost+1) v := by
    simp only [interp,choose,v,w,u]; split <;> rfl
  rw [eq]
  refine ⟨f.grow.join g.grow (by change u.cost+v.cost ≤ u.cost+1+v.cost; omega),
    fun h z _ => ?_⟩
  obtain ⟨i,t,d,r,l⟩ := f.use h (z.prev g.grow)
  obtain ⟨j,t',d',r',l'⟩ := g.use (h.trans_le f.grow.1) z
  refine ⟨j,_,_,.test r r',?_⟩
  change t + t' + guard ≤ 512*(u.cost+1+v.cost)
  change t ≤ 512*u.cost at l
  change t' ≤ 512*v.cost at l'
  unfold guard localTime
  omega

theorem triplet (H : Heap) (x y z : ℕ) :
    Ext H (pack3 H x y z).heap 2 ∧ (pack3 H x y z).ptr < (pack3 H x y z).heap.next :=
  ⟨(Ext.push H (.pair y z)).join (Ext.push _ _) le_rfl,Nat.lt_succ_self _⟩

theorem counted (hs : Models a) (hb : Models b) (H : Heap) (p k : ℕ) :
    Sim (.through a b k) H p (passes (interp b) p (interp a H p) k) k := by
  induction k with
  | zero =>
    have v := hs H p
    refine ⟨v.grow, fun h z _ => ?_⟩
    obtain ⟨i,_,_,r,l⟩ := v.use h z
    exact ⟨i,_,_,.beginLoop r,l⟩
  | succ k ih =>
    let u := passes (interp b) p (interp a H p) k
    let w := stepArg u.heap p k u.ptr
    let v := interp b w.heap w.ptr
    have g := hb w.heap w.ptr
    have e : Ext u.heap w.heap 3 :=
      (Ext.push u.heap (.nat k)).join (triplet _ _ _ _).1 le_rfl
    change Sim _ H p (pay (u.cost+3) v) (k+1)
    refine ⟨(ih.grow.join e le_rfl).join g.grow le_rfl, fun h z hk => ?_⟩
    obtain ⟨i,t,d,r,l⟩ := ih.run h ((z.prev g.grow).prev e) (by omega)
    obtain ⟨j,t',d',r',l'⟩ := g.use (triplet _ _ _ _).2 z
    refine ⟨j,_,_,.more r hk r',?_⟩
    change t+t'+iterate ≤ 512*(u.cost+3+v.cost)
    change t ≤ 512*u.cost at l
    change t' ≤ 512*v.cost at l'
    unfold iterate localTime
    omega

theorem looping (hn : Models c) (hs : Models a) (hb : Models b) :
    Models (.count c a b) := by
  intro H p
  let u := interp c H p
  let k := valN u.heap u.ptr
  let v := passes (interp b) p (interp a u.heap p) k
  have f := hn H p
  have g := counted hs hb u.heap p k
  change Sim _ H p (pay (u.cost+2) v)
  refine ⟨f.grow.join g.grow (by change u.cost+v.cost ≤ u.cost+2+v.cost; omega),
    fun h z _ => ?_⟩
  have zu := z.prev g.grow
  obtain ⟨i,t,d,r,l⟩ := f.use h zu
  obtain ⟨j,t',d',r',l'⟩ := g.run (h.trans_le f.grow.1) z (zu.index i)
  refine ⟨j,_,_,.count r r',?_⟩
  change t + t' + guard ≤ 512*(u.cost+2+v.cost)
  change t ≤ 512*u.cost at l
  change t' ≤ 512*v.cost at l'
  unfold guard localTime
  omega

theorem walkDone (e : ∀ i j, H.mem (restPtr H p) ≠ .pair i j) :
    Sim (.go (.walk a)) H p (hold H (state H p)) := by
  refine ⟨Ext.same _ _,fun h z _ => ?_⟩
  exact ⟨(z.links (z.links h).2).2,_,_,.done z h e,by change stop ≤ 512*1; decide⟩

theorem walking (ha : Models a) : Models (.walk a) := by
  intro H p
  rw [interp]
  suffices ∀ n H p, restPtr H p = n →
      Sim (.go (.walk a)) H p (scan (interp a) H p) from this _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H p hn
    by_cases he : ∃ i j, H.mem (restPtr H p) = .pair i j
    · obtain ⟨x,y,e⟩ := he
      let w := arg3 H p x
      let u := interp a w.heap w.ptr
      let v := pack3 u.heap (ctx H p) y u.ptr
      let out := scan (interp a) v.heap v.ptr
      have eq : restPtr v.heap v.ptr = y := rest3 _ _ _ _
      have expand : scan (interp a) H p =
          if y < restPtr H p then pay (u.cost+5) out else hold H (state H p) := by
        rw [scan]; simp only [e,rest3]; rfl
      rw [expand]
      split
      · rename_i hy
        have f := ha w.heap w.ptr
        have g := ih y (hy.trans_eq hn) v.heap v.ptr eq
        have e₁ : Ext H w.heap 2 := (triplet _ _ _ _).1
        have e₂ : Ext u.heap v.heap 2 := (triplet _ _ _ _).1
        have eg : Ext H v.heap (u.cost+5) :=
          (e₁.join f.grow le_rfl).join e₂ (by change 2+u.cost+2 ≤ u.cost+5; omega)
        refine ⟨eg.join g.grow le_rfl,fun h z _ => ?_⟩
        have zv := z.prev g.grow
        obtain ⟨i,t,d,r,l⟩ := f.use (triplet _ _ _ _).2 (zv.prev e₂)
        obtain ⟨j,t',d',r',l'⟩ := g.use (triplet _ _ _ _).2 z
        refine ⟨j,_,_,.next (zv.prev eg) h e r r',?_⟩
        change t + t' + advance ≤ 512*(u.cost+5+out.cost)
        change t ≤ 512*u.cost at l
        change t' ≤ 512*out.cost at l'
        unfold advance localTime
        omega
      · rename_i bad
        refine ⟨Ext.same _ _,fun h z _ => ?_⟩
        have r : restPtr H p < H.next := (z.links (z.links h).2).1
        have legal := z.sound _ r
        simp only [hold,e] at legal
        exact (bad legal.2).elim
    · have e : ∀ i j, H.mem (restPtr H p) ≠ .pair i j := fun i j h => he ⟨i,j,h⟩
      have eq : scan (interp a) H p = hold H (state H p) := by
        rw [scan]
        cases h : H.mem (restPtr H p) <;> try rfl
        exact (e _ _ h).elim
      rw [eq]
      exact walkDone e

theorem simulate (a : Block) : Models a := by
  induction a with
  | atom op => exact single op
  | one op _ i => exact unary op i
  | two op _ _ i j => exact binary op i j
  | test _ _ _ i j k => exact conditional i j k
  | thenDo _ _ i j => exact sequence i j
  | keep _ _ i j => exact pairing i j
  | walk _ i => exact walking i
  | count _ _ _ i j k => exact looping i j k

theorem compiled [Fmt X] [Fmt Y] (f : Code X Y) (H : Heap) (p : ℕ) :
    Sim (.go (compile f)) H p (execute f H p) := by
  have h := simulate (compile f) H p
  rwa [compile_eq] at h

end RealT4.Ram
