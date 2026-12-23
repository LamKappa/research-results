import Batch

namespace UnknownLocations.Checkpoint
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {vs targets : List V} {x o : V}

def fromVertex (vs : List V) (o x : V) (d : Space V) (targets : List V) :=
  let tr := spanning vs o (fare d)
  let M := minimumPairs vs vs o d ((x,o)::tr)
  recordFirst targets (pathOf x (tr++M))

theorem path_price (d : Space V) (full : ∀ i, i ∈ vs) (nd : vs.Nodup)
    (clean : targets.Nodup) (skip : x ∉ targets) {z : V} {l w : List V}
    (tail : (o::z::l).Perm vs) (cycle : (o::w).Perm vs) :
    (fromVertex vs o x d targets).Perm targets ∧
    via d x o (fromVertex vs o x d targets) ≤ via d z o l + via d o o w / 2 := by
  let tr := spanning vs o (fare d)
  let aug := (x,o)::tr
  let M := minimumPairs vs vs o d aug
  obtain ⟨loc,cov,_⟩ := spanning_valid nd (full o) (fare d)
  have conn : Network.Covers vs [x] tr := by
    intro c root same i hi
    cases co : c o with
    | true => exact cov c (by simpa) same i hi
    | false =>
      have e := cov (fun i => !c i) (by simp [co])
        (fun e h => congrArg (!·) (same e h)) x (full x)
      simp [root x (.head _)] at e
  have good : Local vs aug := fun _ _ => ⟨full _,full _⟩
  obtain ⟨pr,low⟩ := minimum_pairs d o full nd nd good
  have par : parity (tr++M) x o := by
    intro i
    rw [odd_join,pairing_parity pr]
    unfold aug
    rw [odd]
    cases odd i tr <;> simp
  obtain ⟨tour,_,_,price⟩ :=
    euler_walk (local_union loc (pair_local pr good)) (covered_union conn) par
  have visit : targets ⊆ pathOf x (tr++M) := by
    intro i m
    exact (List.mem_cons.mp (tour.includes i (full i))).resolve_left (by grind)
  obtain ⟨perm,b⟩ := record_route d x o clean visit tour.ends
  rw [length,price (fare d) d.symm,sum_append] at b
  have covers : Walks vs z o (l++[o]) := by
    refine ⟨by rw [endpoint_join];rfl,?_,fun _ _ => full _⟩
    intro i m
    have := tail.mem_iff.mpr m
    simp only [List.mem_cons,List.mem_append] at *
    grind
  have tree : sumOn tr (fare d) ≤ via d z o l :=
    tree_below_path d nd (full z) (full o) covers
  have ⟨edges,cut⟩ := cycle_relaxation cycle nd
  obtain ⟨q,matchOk,h⟩ := pairing_le_half d full nd edges cut (full o) good
  have repair : sumOn M (fare d) ≤ via d o o w / 2 := by
    apply Rat.le_trans (low _ matchOk)
    simpa only [via,length,Network.pay,Rat.one_mul] using h
  exact ⟨perm,Rat.le_trans b (by grind)⟩

end UnknownLocations.Checkpoint

namespace UnknownLocations.Checkpoint
open OnlineRTSP.Network

abbrev Node (A : List Job) := {j : Job // j ∈ depot::A}
def space {A : List Job} (m : Calendar A) : Space (Node A) :=
  ⟨fun x y => dist x.val y.val, fun _ => by simp [dist],
   fun _ _ => UnknownLocations.symm _ _,fun x y => m.valid _ x.property _ y.property,
   fun x y z => m.tri _ x.property _ y.property _ z.property⟩
def source (A : List Job) : Node A := ⟨depot,.head _⟩
def inside {A T : List Job} (sub : T ⊆ A) :=
  T.attachWith (fun j => j ∈ depot::A) (fun _ h => .tail _ (sub h))

variable {A T B : List Job} {v : Job} {a : Rat}

def plan (m : Calendar A) (hv : v ∈ depot::A) (sub : T ⊆ A) :=
  (fromVertex (depot::A).attach (source A) ⟨v,hv⟩ (space m) (inside sub)).map Subtype.val

theorem unpack (m : Calendar A) (x : Node A) (l : List (Node A)) :
    via (space m) x (source A) l = walk x.val (l.map Subtype.val) := by
  induction l generalizing x with
  | nil => rw [via_nil];rfl
  | cons y l ih => rw [via_step,List.map_cons,walk,ih];rfl

theorem mapped (sub : T ⊆ A) : (inside sub).map Subtype.val = T := by
  exact List.attachWith_map_subtype_val _

theorem clean {l : List (Node A)} (h : (l.map Subtype.val).Nodup) : l.Nodup :=
  (List.pairwise_map.mp h).imp (fun e u => e (congrArg _ u))

theorem pull_order {l : List Job} (h : l.Perm A) :
    ∃ w : List (Node A), (source A :: w).Perm (depot::A).attach ∧ w.map Subtype.val = l := by
  have s := (List.perm_cons_erase (List.mem_attach _ (source A))).symm
  have p := s.map Subtype.val
  rw [List.map_cons,List.attach_map_subtype_val] at p
  obtain ⟨w,o,e⟩ := Static.pull _ (h.trans p.cons_inv.symm)
  exact ⟨w,(o.cons _).trans s,e⟩

theorem plan_spec (m : Calendar A) (hv : v ∈ depot::A) (sub : T ⊆ A)
    (nd : T.Nodup) (skip : v ∉ T) (ne : A ≠ []) (big : Calendar B)
    (ab : A ⊆ B) (late : ∀ j ∈ A, a ≤ j.time) :
    (plan m hv sub).Perm T ∧ walk v (plan m hv sub) ≤ OPT B - a + OPT B / 2 := by
  obtain ⟨y,o,b⟩ := (optimum B).1
  have small := ab.trans o.symm.subset
  have ndA := m.rows.ids.2
  have bound := b.budget
  have short := (shortcut big (retained A y).1 o.subset (.head _)).1
  obtain ⟨u,su,pay,cap⟩ := b.suffix ne small late
  have smallTail := (shortcut big (retained A u).1 (pay.trans o.subset) (.head _)).2
  obtain ⟨w,cycle,ew⟩ := pull_order (retained_perm ndA small)
  obtain ⟨l,tail,el⟩ := pull_order (retained_perm ndA su)
  cases l with
  | nil =>
    have z := retained_perm ndA su
    rw [← el,List.map_nil] at z
    exact False.elim (ne z.symm.eq_nil)
  | cons z l =>
    have n : (depot::A).attach.Nodup := clean (by
      rw [List.attach_map_subtype_val];exact Paper.nodup m (List.Subset.refl _) ndA)
    have c : (inside sub).Nodup := clean (by rwa [mapped])
    have k : (⟨v,hv⟩ : Node A) ∉ inside sub := by
      intro g
      apply skip
      rw [← mapped sub]
      exact List.mem_map.mpr ⟨_,g,rfl⟩
    obtain ⟨p,q⟩ := path_price (space m) (List.mem_attach _) n c k tail cycle
    have r := p.map Subtype.val
    rw [mapped] at r
    rw [unpack,unpack,unpack,ew] at q
    rw [← el,List.map_cons,tailCost] at smallTail
    change walk v (plan m hv sub) ≤ walk z.val _ + walk depot _ / 2 at q
    exact ⟨r,by grind⟩

#print axioms plan_spec
end UnknownLocations.Checkpoint
