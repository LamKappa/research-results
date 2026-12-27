import Candidate.Offline2087.CutRow

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (vs : List V) (l : List E) (P : List (Row E)) (d : List (Demand V E))

def fullModel := P.map encodeRow ++ d.flatMap (fun t => t.allRows vs)
def queryModel (x : Vec E) :=
  P.map encodeRow ++ d.map (fun t => t.worst vs l x)
def separate : SelectRule E := fun eps x => scanPlanes l (queryModel vs l P d x) eps x
def solveCuts (seed : E) (B : Nat) :=
  recover l seed l B (bound l (P.map encodeRow)+2) (separate vs l P d)

def fitting (B : Nat) (x : Vec E) :=
  ok l B P x ∧ ∀ t ∈ d, t.validAt l x

structure Clean (vs : List V) (l : List E) (d : List (Demand V E)) : Prop where
  full : ∀ v, v ∈ vs
  entries : ∀ v, v ∈ l
  distinct : l.Nodup
  nontrivial : ∀ t ∈ d, t.customer≠t.source

variable {vs l P d}

theorem Clean.cover (a : Clean vs l d) (P : List (Row E)) {x : Vec E}
    (nn : ∀ e ∈ l, 0 ≤ x e) :
    queryModel vs l P d x ⊆ fullModel vs P d ∧
    ∀ r ∈ fullModel vs P d, ∃ t ∈ queryModel vs l P d x,
      value l x r ≤ value l x t ∧ r.limit=t.limit := by
  have pick (t) (m : t ∈ d) := t.separator a.full a.distinct (a.entries t.goal) (a.nontrivial t m) nn
  constructor
  · intro t k
    rcases List.mem_append.mp k with v|v
    · exact List.mem_append_left _ v
    · obtain ⟨g,n,rfl⟩ := List.mem_map.mp v
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,n,(pick g n).1⟩)
  · intro t k
    rcases List.mem_append.mp k with v|v
    · exact ⟨_,List.mem_append_left _ v,Rat.le_refl,rfl⟩
    · obtain ⟨g,n,u⟩ := List.mem_flatMap.mp v
      exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨g,n,rfl⟩),(pick g n).2 _ u⟩

theorem Clean.rule (a : Clean vs l d) (P : List (Row E)) (B : Nat) :
    CorrectRule l (fullModel vs P d) B (separate vs l P d) := by
  intro eps _ x box
  obtain ⟨sub,major⟩ := a.cover P (fun e h => (box e h).1)
  have ans := scan_right l (queryModel vs l P d x) B eps x box
  unfold separate
  cases e : scanPlanes l (queryModel vs l P d x) eps x with
  | none =>
    rw [e] at ans
    intro r k
    obtain ⟨t,m,v,g⟩ := major _ k
    rw [g];exact Rat.le_trans v (ans t m)
  | some r =>
    rw [e] at ans
    exact ⟨sub ans.1,ans.2⟩

theorem Clean.conditions (a : Clean vs l d) (P : List (Row E)) (seed : E) (B : Nat) :
    Conditions l l seed B (bound l (P.map encodeRow)+2) (fullModel vs P d) (separate vs l P d) := by
  refine ⟨a.entries,a.distinct,a.entries _,a.rule _ _,?_,by omega⟩
  intro r m j u
  rcases List.mem_append.mp m with p|p
  · exact Rat.le_trans (bounded l _ r p j u)
      (Rat.natCast_le_natCast.mpr (Nat.le_add_right ..))
  · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp p
    obtain ⟨S,_,e⟩ := (v.all_iff a.full _).mp k
    rw [e]
    refine Rat.le_trans (v.modest_half S j) ?_
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    have := Rat.natCast_nonneg (a:=bound l (P.map encodeRow));grind

theorem Clean.equiv (a : Clean vs l d) (P : List (Row E)) (B : Nat) (x : Vec E) :
    valid l (boxed l B (fullModel vs P d)) x ↔ fitting l P d B x := by
  rw [fullModel,boxed,←List.append_assoc,concat_valid]
  change valid l (boxed l B (P.map encodeRow)) x ∧ _ ↔ _
  rw [system_iff l a.entries a.distinct,fitting]
  apply and_congr Iff.rfl
  constructor
  · intro h t m
    exact (t.branch a.full a.distinct (a.entries _) _).mp
      (fun _ w => h _ (List.mem_flatMap.mpr ⟨_,m,w⟩))
  · intro h c k
    obtain ⟨t,m,w⟩ := List.mem_flatMap.mp k
    exact (t.branch a.full a.distinct (a.entries _) _).mpr (h t m) _ w

theorem Clean.solve (a : Clean vs l d) (P : List (Row E)) (seed : E) (B : Nat) :
    match solveCuts vs l P d seed B with
    | none => ¬∃ x, fitting l P d B x
    | some t => fitting l P d B (Stored.lookup 0 t) := by
  have h := (a.conditions P seed B).solves
  unfold solveCuts
  cases eq : recover l seed l B (bound l (P.map encodeRow)+2) (separate vs l P d) with
  | none =>
    rw [eq] at h
    rintro ⟨x,m⟩
    exact h ⟨x,(a.equiv P B x).mpr m⟩
  | some t =>
    rw [eq] at h
    exact (a.equiv P B _).mp h.1

end Offline2087.LP
