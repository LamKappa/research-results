import Candidate.Offline2087.Boards
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V}
    {K Q : Nat} {A : Rat}
variable {P : Query C V} {B N M : Nat} {L : List (Rent.Payment V)}
    {r : Book C V} {γ : Rat} {l : List (Side V)} {a : Ground V}


structure Scope (f : Field C V) (K : Nat) (S T : Side V) (g : Routes C V)
    (L : List (Rent.Payment V)) : Prop where
  zone : WithinSet T S
  name : T∈candidates f S K
  load : (hits g T).length≤Rent.threshold
  nested : ∀ s∈L, Nested s.side T

structure Trial (f : Field C V) (B N M K : Nat) (S : Side V) (p : Post C V)
    (g : Routes C V) (a : Ground V) (L : List (Rent.Payment V))
    (γ : Rat) (P : Query C V) : Prop where
  grid : Grid f N M
  legal : Legal f S p g
  markers : p.length≤K
  size : g.length≤B
  survey : Survey f S K a
  saving : a.Bound g L
  cost : 2≤γ
  past : Sufficient f γ B (childPorts K) P

namespace Trial
variable (w : Trial f B N M K S p g a L γ P)
include w

theorem root : Scope f K S S g L := by
  refine ⟨fun _ m => m,.head _,?_,?_⟩
  · have r : hits g S=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e m
      obtain ⟨u,v⟩ := hit_iff.mp m
      exact v ((w.legal.roads _ u).1.trans (w.legal.roads _ u).2.symm)
    rw [r];exact Nat.zero_le _
  · intro s m _
    exact .inl (w.survey.split (w.saving.legal _ m) w.grid.toRegular).1

theorem portion {U : Side V} (h : Selected L U) : Scope f K S U g L := by
  obtain ⟨s,m,rfl⟩ := h
  have t := w.saving.legal _ m
  exact ⟨(w.survey.split t w.grid.toRegular).1,.tail _ (w.survey.legal t),
    w.saving.small s m,fun _ u => w.saving.family _ u s m⟩

theorem size_limit (q : Front L T l) : l.length≤K+1 :=
  Nat.le_trans (q.limit (W:=a.W) (fun _ m => (w.saving.legal _ m).touches)) w.survey.count

theorem step (z : Scope f K S T g L) (q : Front L T l)
    (children : ∀ u∈l, Achieved f γ g p L r u) :
    Achieved f γ g p L (pages f N M K P S r) T := by
  let y := rest T l
  let X := exterior g T (y::l)
  have m := w.size_limit q
  have narrow (x) (v : x∈l) := (w.portion (q.each x v).1).load
  have width : (doors p g y).length ≤ childPorts K := by
    have c : (hits g y).length ≤ (K+2)*Rent.threshold :=
      Nat.le_trans (rest_budget z.load narrow) (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_trans post_size (Nat.add_le_add w.markers c)
  have ports : (doors p g T).length≤joinPins K :=
    Nat.le_trans post_size (Nat.add_le_add w.markers z.load)
  have extra : X.length≤joins K :=
    Nat.le_trans (cross_budget narrow) (Nat.mul_le_mul_right _ m)
  have in₀ : WithinSet y S := cover_sub (q.district.sub (.head _)) z.zone
  obtain ⟨v,k,u,c⟩ := w.past y (doors p g y) (inner y g) (inner_legal w.legal in₀)
    width (Nat.le_trans (inner_size ..) w.size)
  obtain ⟨xs,sub,eq,t⟩ := choose_all children
  have count : xs.length≤K+1 := by rw [←List.length_map (f:=Prod.fst),eq];exact m
  let t₀ := (y,v)::xs
  have e : t₀.map Prod.fst = y::l := by simp only [t₀,List.map_cons,eq]
  have a₀ : District T (t₀.map Prod.fst) := by rw [e];exact q.district
  have result (w₁) (j : w₁∈t₀) :
      Fits f w₁.1 (doors p g w₁.1) (inner w₁.1 g) w₁.2 ∧
        Charges f γ L (inner w₁.1 g) w₁.2 := by
    rcases List.mem_cons.mp j with rfl|b
    · exact ⟨u,Charges.full c (q.blank z.nested f.d g)⟩
    · exact t w₁ b
  have legal := compose w.legal z.zone a₀ (fun _ j => (result _ j).1)
  have paid := Charges.combine a₀ (show 1≤γ by have := w.cost;grind)
    (fun _ j => (result _ j).2)
  rw [e] at legal paid
  apply pages_ok w.grid z.name ports _ legal paid
  apply List.mem_flatMap.mpr
  refine ⟨xs,choices_iff.mpr ⟨sub,count⟩,?_⟩
  rw [eq]
  exact List.mem_flatMap.mpr ⟨X,choices_iff.mpr ⟨fun _ _ => w.grid.toRegular.edge _,extra⟩,
    List.mem_map.mpr ⟨v,k,rfl⟩⟩

theorem book (n : Nat) (z : Scope f K S T g L) (fuel : (land f T).length<n) :
    Achieved f γ g p L (run f N M K P S n) T := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    obtain ⟨l,q⟩ := maximal w.saving.family T
    apply w.step z q
    intro U m
    have d := q.each U m
    have k := smaller w.grid.toRegular d.2
    exact ih (w.portion d.1) (by omega)

theorem improved (k : γ-Rent.gain ≤ A) :
    ∃ h∈collect f N M K P S, Fits f S p g h ∧ Attains f g h A := by
  obtain ⟨h,m,x,p⟩ := w.book ((land f S).length+1) w.root (Nat.lt_succ_self _)
  rw [w.legal.root_doors,root_edges w.legal.roads] at x
  rw [root_edges w.legal.roads] at p
  have price := w.saving.charged
  rw [w.survey.cost] at price
  exact ⟨h,List.mem_map.mpr ⟨_,m,rfl⟩,x,p.gain w.cost price k⟩
end Trial
end Offline2087.Blocks
