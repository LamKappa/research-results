import RealT4.Stair

noncomputable section
namespace RealT4.Board
open RealT4.Ordered

abbrev Request := Item × Pt
abbrev Answer := Bool × Pt
abbrev Report := ℕ × Answer

def requests (g : Grid) (cs : Block) : List Request :=
  cs.flatMap (fun t => (path g t.1).map (fun u => (t,u)))

structure Reports (x : Instance) (rs : List Report) : Prop where
  sound : ∀ r ∈ rs, r.2.1=true → ∃ c ∈ C x, c.2=r.1 ∧ found x c.1 r.2.2
  full : ∀ c ∈ C x, possible x c.1 → ∃ r ∈ rs, r.1=c.2 ∧ r.2.1=true

variable {x : Instance} {g : Grid}

theorem request_iff {cs : Block} {q : Request} :
    q ∈ requests g cs ↔ q.1 ∈ cs ∧ q.2 ∈ path g q.1.1 := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact ⟨hc,hu⟩
  · rintro ⟨hc,hu⟩
    exact List.mem_flatMap.mpr ⟨_,hc,List.mem_map.mpr ⟨_,hu,rfl⟩⟩

theorem request_length (hg : OrderedGrid g) (cs : Block) :
    (requests g cs).length=cs.length*(2*blocks g) := by
  induction cs with
  | nil => simp [requests]
  | cons c cs ih =>
    change ((path g c.1).map (fun u => (c,u)) ++ requests g cs).length=_
    rw [List.length_append,List.length_map,ih,path_len hg,List.length_cons,Nat.succ_mul cs.length,add_comm]

theorem report_cells (h : Covers g x) (result : Request → Report)
    (hs : ∀ q ∈ requests g (C x),
      (result q).1=q.1.2 ∧
      ((result q).2.1=true → found x q.1.1 (result q).2.2) ∧
      (localHit g q.1.1 q.2 → (result q).2.1=true)) :
    Reports x ((requests g (C x)).map result) := by
  constructor
  · intro r hr he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact ⟨q.1,(request_iff.mp hq).1,(hs _ hq).1.symm,(hs _ hq).2.1 he⟩
  · intro c hc hp
    obtain ⟨u,hu,he⟩ := h.locate hp
    obtain ⟨v,hv,hk⟩ := path_covers h.toOrderedGrid hu he
    have ht : (c,v) ∈ requests g (C x) := request_iff.mpr ⟨hc,hv⟩
    exact ⟨result (c,v),List.mem_map_of_mem ht,(hs _ ht).1,(hs _ ht).2.2 hk⟩

end RealT4.Board

namespace RealT4.Random
open RealT4.Board RealT4.Ordered

def initial (g : Grid) (q : Request) : Job :=
  let t := q.1
  let u := q.2
  if value g u bot=t.1 then (t,u,bot,bot)
  else if value g u (top g)=t.1 then (t,u,top g,top g)
  else (t,u,bot,top g)

def jobs (g : Grid) (cs : Block) := (requests g cs).map (initial g)
def report (g : Grid) (t : Job) : Report :=
  (t.1.2,decide (lo g t.2=t.1.1),witness g t.2.1 t.2.2.1)

def results (h : ℕ) (g : Grid) (cs : Block) (s : Tape) :=
  (complete h g (jobs g cs) s).map (report g)

variable {g : Grid} {x : Instance}

theorem initial_sound (p : OrderedGrid g) (q : Request) (hu : fine (blocks g) q.2) :
    legal g (initial g q) ∧ (initial g q).1=q.1 ∧ (initial g q).2.1=q.2 ∧
      (localHit g q.1.1 q.2 → live g (initial g q)) := by
  dsimp only [initial]
  split
  · rename_i e
    exact ⟨⟨hu,p.bottom,p.bottom⟩,rfl,rfl, fun _ => Or.inl
      ⟨finish g (q.1,q.2,bot,bot) bot,e⟩⟩
  · rename_i el
    split
    · rename_i e
      exact ⟨⟨hu,p.topBound,p.topBound⟩,rfl,rfl,fun _ => Or.inl
        ⟨finish g (q.1,q.2,bot,bot) (top g),e⟩⟩
    · rename_i eu
      refine ⟨⟨hu,p.bottom,p.topBound⟩,rfl,rfl,?_⟩
      rintro ⟨a,ha,he⟩
      obtain ⟨hl,hh⟩ := p.extreme q.2 ha
      have hlo := lt_of_le_of_ne hl (fun h => el (h.trans he))
      have hhi := lt_of_le_of_ne hh (fun h => eu (h.symm.trans he))
      exact Or.inr ⟨a,in_window.mpr ⟨ha,hlo,hhi⟩,he⟩

theorem jobs_legal (p : OrderedGrid g) (cs : Block) :
    ∀ t ∈ jobs g cs, legal g t := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  exact (initial_sound p q (path_good p _ _ (request_iff.mp hq).2)).1

theorem result_spec (p : Covers g x) {h : ℕ} (cap : area g < 2^h) (s : Tape) :
    Reports x (results h g (C x) s) := by
  let ts := jobs g (C x)
  let ans := fun q => report g (outOne h g ts s (initial g q))
  have he : results h g (C x) s = (requests g (C x)).map ans := by
    unfold results
    rw [complete_eq,jobs,List.map_map,List.map_map]
    rfl
  rw [he]
  apply report_cells p
  intro q hq
  have ht : initial g q ∈ ts := List.mem_map_of_mem hq
  obtain ⟨ok,et,eu,live⟩ :=
    initial_sound p.toOrderedGrid q (path_good p.toOrderedGrid _ _ (request_iff.mp hq).2)
  let y := outOne h g ts s (initial g q)
  obtain ⟨hr,_,sol⟩ := complete_one cap ht ok s
  have hy : y.1=q.1 := hr.1.trans et
  refine ⟨congrArg Prod.snd hy,?_,?_⟩
  · intro yes
    have eh : lo g y.2=y.1.1 := of_decide_eq_true yes
    exact p.actual (eh.trans (congrArg Prod.fst hy))
  · intro ex
    exact decide_eq_true (sol (live ex))

end RealT4.Random
