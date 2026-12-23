import StaticCore.JoinDecision
namespace OnlineRTSP.Join
open Network Polytope
variable {E V : Type}

def Repair (p : Instance V E) (j : List E) :=
  ∀ c, toggle j (cross p c)=rhs p c

def Witness (p : Instance V E) (l : List E) (w : E → Nat) (B : Nat) (j : List E) :=
  j.Nodup ∧ j ⊆ l ∧ Repair p j ∧ totalBits w j ≤ B

theorem total_perm {x y : List E} (a : x.Perm y) (w : E → Nat) :
    totalBits w x=totalBits w y := by
  apply Rat.natCast_inj.mp
  rw [←cost_count,←cost_count];exact sum_perm a _

theorem total_sublist {x y : List E} (a : x.Sublist y) (w : E → Nat) :
    totalBits w x ≤ totalBits w y := by
  induction a with
  | slnil => exact Nat.le_refl _
  | cons i _ ih => rw [totalBits];omega
  | cons_cons i _ ih => rw [totalBits,totalBits];omega

theorem recover_list {p : Instance V E} {l : List E} {f : Mask E}
    (h : Solves p l f) : Repair p (l.filter f) := by
  intro c;rw [toggle_filter];exact h c

variable [DecidableEq E] {l j : List E} {p : Instance V E} {w : E → Nat} {B : Nat}

theorem use_bits (nd : l.Nodup) (b : j.Nodup) (h : j ⊆ l) :
    (l.filter fun i => decide (i ∈ j)).Perm j := by
  apply (List.perm_ext_iff_of_nodup (nd.filter _) b).mpr
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun t => ⟨h t,t⟩⟩

theorem witness_iff (nd : l.Nodup) :
    BoundedJoin p l w B ↔ ∃ j, Witness p l w B j := by
  constructor
  · rintro ⟨f,a,k⟩
    exact ⟨_,nd.filter f,List.filter_sublist.subset,recover_list a,k⟩
  · rintro ⟨u,a,sub,t,b⟩
    have eq := use_bits nd a sub
    refine ⟨fun i => decide (i ∈ u),?_,?_⟩
    · intro c
      rw [←t c,←toggle_perm eq,toggle_filter];rfl
    · rw [expense,total_perm eq];exact b

def prune (yes : List E → Bool) : List E → List E → List E
  | [],current => current
  | e::es,current =>
    let smaller := current.erase e
    if yes smaller then prune yes es smaller else prune yes es current

structure Irreducible (p : Instance V E) (w : E → Nat) (B : Nat) (todo orig final : List E) : Prop where
  clean : final.Nodup
  sub : final ⊆ orig
  valid : BoundedJoin p final w B
  forced : ∀ j, Witness p final w B j → ∀ i ∈ todo, i ∈ final → i ∈ j

theorem prune_correct {yes : List E → Bool}
    (exactTest : ∀ z : List E, z.Nodup → (yes z=true ↔ BoundedJoin p z w B))
    (todo : List E) (nd : l.Nodup) (ok : BoundedJoin p l w B) :
    Irreducible p w B todo l (prune yes todo l) := by
  induction todo generalizing l with
  | nil => exact ⟨nd,fun _ t => t,ok,by simp⟩
  | cons i is ih =>
    simp only [prune]
    split
    · rename_i h
      have step := ih (nd.erase i) ((exactTest _ (nd.erase i)).mp h)
      refine ⟨step.clean,fun _ m => in_previous (step.sub m),step.valid,?_⟩
      intro t w j q m
      rcases List.mem_cons.mp q with rfl|q
      · have member := in_previous (step.sub m)
        exact False.elim (gone nd member _ (step.sub m) rfl)
      · exact step.forced t w j q m
    · rename_i h
      have step := ih nd ok
      refine ⟨step.clean,step.sub,step.valid,?_⟩
      intro t u j q m
      rcases List.mem_cons.mp q with rfl|q
      · by_cases yes : j ∈ t
        · exact yes
        apply False.elim
        apply h
        rw [exactTest _ (nd.erase _),witness_iff (nd.erase _)]
        refine ⟨t,u.1,?_,u.2.2⟩
        intro e me
        have hit := (List.perm_cons_erase (step.sub m)).mem_iff.mp (step.sub (u.2.1 me))
        exact (List.mem_cons.mp hit).resolve_left (fun eq => yes (eq ▸ me))
      · exact step.forced t u _ q m

theorem prune_final {yes : List E → Bool}
    (exactTest : ∀ z : List E, z.Nodup → (yes z=true ↔ BoundedJoin p z w B))
    (nd : l.Nodup) (ok : BoundedJoin p l w B) :
    Witness p l w B (prune yes l l) := by
  have k := prune_correct exactTest l nd ok
  obtain ⟨q,h⟩ := (witness_iff k.clean).mp k.valid
  have perm := (List.perm_ext_iff_of_nodup k.clean h.1).mpr
    (fun i => ⟨fun m => k.forced q h i (k.sub m) m,fun m => h.2.1 m⟩)
  exact ⟨k.clean,k.sub,fun c => (toggle_perm perm _).trans (h.2.2.1 c),
    by rw [total_perm perm];exact h.2.2.2⟩

def cheapestJoin (check : Detector V E) (p : Instance V E) (l : List E) (w : E → Nat) :=
  let budget := binaryMin (fun B => decision check p w B l) (totalBits w l)
  prune (decision check p w budget) l l

structure Least (p : Instance V E) (l : List E) (w : E → Nat) (a : List E) : Prop where
  simple : a.Nodup
  original : a ⊆ l
  valid : Repair p a
  minimal : ∀ b, b.Nodup → b ⊆ l → Repair p b → totalBits w a ≤ totalBits w b

theorem get_cheapest [DecidableEq V] {vs : List V} (full : ∀ v, v ∈ vs) (vn : vs.Nodup)
    {check : Detector V E} (reliable : Detects check) (nd : l.Nodup)
    {b : List E} (clean : b.Nodup) (sub : b ⊆ l) (h : Repair p b) :
    Least p l w (cheapestJoin check p l w) := by
  have d (B) (u : List E) (k : u.Nodup) := decision_iff (p:=p) (w:=w) (B:=B) full vn reliable k
  let hit := fun B => decision check p w B l
  have up : Upward hit := by
    intro i j le k
    obtain ⟨f,a,b⟩ := (d i l nd).mp k
    exact (d j l nd).mpr ⟨f,a,Nat.le_trans b le⟩
  have init : hit (totalBits w l)=true := by
    have m := use_bits nd clean sub
    have b0 := total_sublist (List.filter_sublist (l:=l) (p:=fun i => decide (i ∈ b))) w
    rw [total_perm m] at b0
    exact (d _ l nd).mpr ((witness_iff nd).mpr ⟨b,clean,sub,h,b0⟩)
  obtain ⟨yes,least⟩ := optimize up init
  have k := prune_final (d _) nd ((d _ l nd).mp yes)
  refine ⟨k.1,k.2.1,k.2.2.1,?_⟩
  intro v nd' s m
  exact Nat.le_trans k.2.2.2 (least _ ((d _ l nd).mpr
    ((witness_iff nd).mpr ⟨v,nd',s,m,Nat.le_refl _⟩)))

end OnlineRTSP.Join
