import Candidate.Offline2087.Augment
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Quota

variable {V : Type} {vs : List V} {w : Edge V → Rat} {x y : V}
    {l : List V}
def length (w : Edge V → Rat) (x : V) (l : List V) :=
  sumOn (Network.moves x l) w
def walk (w : Edge V → Rat) (x y : V) (l : List V) := length w x (l++[y])

theorem length_append (w : Edge V → Rat) (x : V) (l t : List V) :
    length w x (l++t)=length w x l+length w (endpoint x l) t := by
  rw [length,moves_join,sum_append];rfl

theorem walk_join (w : Edge V → Rat) (x y z : V) (l t : List V) :
    walk w x z (l++y::t)=walk w x y l + walk w y z t := by
  have e : (l++y::t)++[z]=(l++[y])++(t++[z]) := by simp
  rw [walk,e,length_append,endpoint_join];rfl

theorem nn (u : ∀ e, 0≤w e) (x y : V) (l : List V) : 0≤walk w x y l :=
  nn_sum (l:=moves x (l++[y])) (fun e _ => u e)

theorem collision {l : List V} (h : ¬l.Nodup) :
    ∃ a b c v, l=a++v::(b++v::c) := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons x l ih =>
    by_cases q : x∈l
    · obtain ⟨b,c,e⟩ := List.append_of_mem q
      exact ⟨[],b,c,x,by rw [e];rfl⟩
    have d : ¬l.Nodup := fun p => h (List.nodup_cons.mpr ⟨q,p⟩)
    obtain ⟨a,b,c,v,rfl⟩ := ih d
    exact ⟨x::a,b,c,v,rfl⟩

theorem simple_path (all : ∀ v, v∈vs) (u : ∀ e, 0≤w e) (x y : V) (l : List V) :
    ∃ t : List V, t.length ≤ vs.length ∧ walk w x y t≤walk w x y l := by
  suffices ∀ n : Nat, ∀ l : List V, l.length=n →
      ∃ t : List V, t.length ≤ vs.length ∧ walk w x y t≤walk w x y l from this _ _ rfl
  intro n;induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l c
    by_cases d : l.Nodup
    · exact ⟨l,Comparison.totals d (fun _ _ => all _),Rat.le_refl⟩
    obtain ⟨a,b,t,z,rfl⟩ := collision d
    have k : (a++z::t).length<n := by simp only [List.length_append,List.length_cons] at *;omega
    obtain ⟨v,q,r⟩ := ih _ k _ rfl
    refine ⟨v,q,Rat.le_trans r ?_⟩
    rw [walk_join,walk_join w x z y a (b++z::t),walk_join]
    have := nn u z z b;grind

theorem shorten [DecidableEq V] (all : ∀ v, v∈vs) (u : ∀ e, 0≤w e)
    (x y : V) (l s : List V) (sub : s⊆l) :
    ∃ t : List V, t.length+1 ≤ (s.length+1)*(vs.length+1) ∧ s⊆t ∧ walk w x y t≤walk w x y l := by
  suffices ∀ n : Nat, ∀ s l : List V, ∀ x y, s⊆l → s.length=n →
      ∃ t : List V, t.length+1 ≤ (s.length+1)*(vs.length+1) ∧ s⊆t ∧ walk w x y t≤walk w x y l
      from this _ s l x y sub rfl
  intro n;induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s l x y k z
    cases s with
    | nil =>
      obtain ⟨t,g,m⟩ := simple_path all u x y l
      exact ⟨t,by simp;exact g,fun _ g => False.elim (by contradiction),m⟩
    | cons a s =>
      obtain ⟨L,R,rfl⟩ := List.append_of_mem (k (.head _))
      let P := fun x => decide (x∈L)
      let Q := fun x => !(P x)
      let trim := s.filter (fun x => decide (x≠a))
      have h : trim.length≤s.length := List.length_filter_le ..
      have p : (trim.filter P).length+(trim.filter Q).length=trim.length := by
        have := (List.filter_append_perm P trim).length_eq
        rw [List.length_append] at this;exact this
      rw [List.length_cons] at z
      have f (m) (v : m∈trim) : m∈L ∨ m∈R := by
        obtain ⟨t,w⟩ := List.mem_filter.mp v
        have y := k (.tail _ t);simp only [List.mem_append,List.mem_cons] at y;grind
      obtain ⟨b,w,m,d⟩ := ih _ (show (trim.filter P).length<n by omega) _ L x a
        (fun x g => of_decide_eq_true (List.mem_filter.mp g).2) rfl
      obtain ⟨c,v,j,r⟩ := ih _ (show (trim.filter Q).length<n by omega) _ R a y (by
        intro x g
        obtain ⟨r,t⟩ := List.mem_filter.mp g
        have := f _ r;unfold Q P at t;grind) rfl
      refine ⟨b++a::c,?_,?_,?_⟩
      · have a₀ := Nat.mul_le_mul_right (vs.length+1) (show
          ((trim.filter P).length+1)+((trim.filter Q).length+1) ≤ (a::s).length+1 by
            rw [List.length_cons];omega)
        rw [Nat.add_mul] at a₀
        apply Nat.le_trans _ a₀
        apply Nat.le_trans _ (Nat.add_le_add w v)
        rw [List.length_append,List.length_cons];omega
      · intro x t
        by_cases e : x=a
        · rw [e];exact List.mem_append_right _ (.head _)
        have k : x∈trim := List.mem_filter.mpr ⟨(List.mem_cons.mp t).resolve_left e,decide_eq_true e⟩
        by_cases off : x∈L
        · exact List.mem_append_left _ (m (List.mem_filter.mpr ⟨k,decide_eq_true off⟩))
        · exact List.mem_append_right _ (.tail _ (j (List.mem_filter.mpr ⟨k,by simp [Q,P,off]⟩)))
      · rw [walk_join,walk_join];grind

theorem compact [DecidableEq V] (all : ∀ v, v∈vs)
    (u : ∀ e, 0≤w e) (x y : V) (l : List V) :
    ∃ t : List V, t.length+1 ≤ (vs.length+1)*(vs.length+1) ∧ l⊆t ∧ walk w x y t≤walk w x y l := by
  let S := vs.filter (fun v => decide (v∈l))
  obtain ⟨v,p,m,k⟩ := shorten all u x y l S (fun _ t => of_decide_eq_true (List.mem_filter.mp t).2)
  have b : S.length≤vs.length := List.length_filter_le ..
  exact ⟨v,Nat.le_trans p (Nat.mul_le_mul_right _ (by omega)),
    fun a t => m (List.mem_filter.mpr ⟨all _,decide_eq_true t⟩),k⟩
end Offline2087.Priority
