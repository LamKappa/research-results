import Candidate.Offline2087.Neighbor

namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota
variable {V : Type}
abbrev Parts (V : Type) := List (Side V)

def disjoint (C D : Side V) := ∀ v, C v=true → D v=false
def inhabited (C : Side V) := ∃ v, C v=true
def contained (C D : Side V) := ∀ v, C v=true → D v=true
def avoids (C : Side V) (e : Edge V) := C e.1=false ∧ C e.2=false

theorem disjoint.flip {C D : Side V} (h : disjoint C D) : disjoint D C := by
  intro v t;have := h v;grind
theorem disjoint.not_equal {C D : Side V} (h : disjoint C D) (c : inhabited C) : C ≠ D := by
  obtain ⟨v,t⟩ := c
  intro eq
  have k := h v t
  rw [←eq,t] at k;contradiction
theorem trans {X Y Z : Side V} (u : contained X Y) (v : contained Y Z) : contained X Z :=
  fun i m => v i (u i m)

def partsAt (a : Parts V) (v : V) := a.filter (fun C => C v)
structure Partition (a : Parts V) : Prop where
  nonempty : ∀ C ∈ a, inhabited C
  one : ∀ v, (partsAt a v).length=1

def meeting (a : Parts V) (e : Edge V) := a.filter (fun C => crosses C e)
def others (a : Parts V) (e : Edge V) := a.filter (fun C => !(crosses C e))
def fuse (a : Parts V) (e : Edge V) := united (meeting a e) :: others a e
def openEdge (a : Parts V) (e : Edge V) := ∃ C ∈ a, crosses C e=true

variable {a : Parts V} {C D : Side V} {e : Edge V}

theorem one_card (a : Parts V) (v : V) :
    sumOn a (fun C => Quota.bit (C v)) = ((partsAt a v).length:Rat) := by
  have e := sumOn_constant (partsAt a v) 1
  rw [Rat.mul_one,partsAt,Join.sum_mask] at e
  exact e

theorem Partition.find (h : Partition a) (v : V) : ∃ C ∈ a, C v=true := by
  obtain ⟨C,c⟩ := List.length_eq_one_iff.mp (h.one v)
  have m : C ∈ partsAt a v := by rw [c];exact .head _
  exact ⟨_,List.mem_filter.mp m⟩

theorem Partition.eq (h : Partition a) (c : C ∈ a) (d : D ∈ a) {v : V}
    (x : C v=true) (y : D v=true) : C=D := by
  obtain ⟨B,t⟩ := List.length_eq_one_iff.mp (h.one v)
  have m : C ∈ partsAt a v := List.mem_filter.mpr ⟨c,x⟩
  have n : D ∈ partsAt a v := List.mem_filter.mpr ⟨d,y⟩
  rw [t] at m n
  exact (List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm

theorem Partition.sep (h : Partition a) (c : C ∈ a) (d : D ∈ a) (n : C≠D) :
    disjoint C D := by
  intro v m
  have q : D v≠true := fun t => n (h.eq c d m t)
  grind

theorem Partition.count (h : Partition a) (vs : List V) : partition vs a := by
  intro v _
  rw [one_card,h.one,Rat.natCast_ofNat]

theorem Partition.perm (h : Partition a) {b : Parts V} (p : a.Perm b) : Partition b := by
  refine ⟨fun C m => h.nonempty _ (p.mem_iff.mpr m),fun v => ?_⟩
  exact (p.filter _).length_eq.symm.trans (h.one v)

theorem Partition.nodup (h : Partition a) : a.Nodup := by
  classical
  apply List.nodup_iff_count.mpr
  intro C
  by_cases m : C ∈ a
  · obtain ⟨v,q⟩ := h.nonempty C m
    have b : a.count C = (partsAt a v).count C := by
      exact (List.count_filter (p:=fun F : Side V => F v) (l:=a) (a:=C) q).symm
    rw [b,←h.one v]
    exact List.count_le_length
  · rw [List.count_eq_zero.mpr m];exact Nat.zero_le _

structure Merge (a : Parts V) (e : Edge V) (X Y : Side V) (l : Parts V) : Prop where
  old : a.Perm (X::Y::l)
  Xs : X e.1=true
  Xt : X e.2=false
  Ys : Y e.1=false
  Yt : Y e.2=true
  neither : ∀ C ∈ l, avoids C e
  next : fuse a e=join X Y::l

theorem pair_swap {A : Type} {x y : A} (l : List A) : (x::y::l).Perm (y::x::l) :=
  List.Perm.swap .. 

theorem Partition.split (h : Partition a) (t : openEdge a e) :
    ∃ X Y l, Merge a e X Y l := by
  obtain ⟨X,u,px⟩ := h.find e.1
  obtain ⟨Y,v,py⟩ := h.find e.2
  have ne : X≠Y := by
    obtain ⟨C,w,k⟩ := t
    have one := h.eq w u (v:=e.1)
    have two := h.eq w v (v:=e.2)
    intro eq
    subst Y
    by_cases l : C e.1=true
    · have q := one l px
      rw [q,crosses,px,py] at k
      contradiction
    · have p : C e.2=true := by unfold crosses at k;grind
      have q := two p py
      rw [q,crosses,px,py] at k
      contradiction
  have dis := h.sep u v ne
  have x₂ := dis.flip _ py
  have y₁ := dis _ px
  have x : (fun C => crosses C e) X = true := by simp [crosses,px,x₂]
  have y : (fun C => crosses C e) Y = true := by simp [crosses,py,y₁]
  classical
  let r := a.erase X
  have p : a.Perm (X::r) := List.perm_cons_erase u
  have ym : Y ∈ r := (List.mem_cons.mp (p.mem_iff.mp v)).resolve_left (Ne.symm ne)
  let l := r.erase Y
  have q : a.Perm (X::Y::l) := p.trans (List.Perm.cons _ (List.perm_cons_erase ym))
  have free (C : Side V) (m : C ∈ l) : avoids C e := by
    have z := q.mem_iff.mpr (.tail _ (.tail _ m))
    have k := List.nodup_cons.mp (q.nodup_iff.mp h.nodup)
    have l₁ : C ≠ X := fun r => k.1 (.tail _ (r ▸ m))
    have l₂ : C ≠ Y := fun r => (List.nodup_cons.mp k.2).1 (r ▸ m)
    exact ⟨h.sep u z (Ne.symm l₁) _ px,h.sep v z (Ne.symm l₂) _ py⟩
  have off (C : Side V) (m : C ∈ l) : crosses C e=false := by
    have j := free C m;rw [crosses,j.1,j.2];rfl
  have p₁ : (meeting a e).Perm [X,Y] := by
    have f := q.filter (fun C => crosses C e)
    have z : l.filter (fun C => crosses C e)=[] :=
      List.filter_eq_nil_iff.mpr (fun C m => by simp [off C m])
    simp only [List.filter_cons,x,y,ite_true,z] at f
    exact f
  have p₂ : (others a e).Perm l := by
    have f := q.filter (fun C => !(crosses C e))
    have z : l.filter (fun C => !(crosses C e))=l :=
      List.filter_eq_self.mpr (fun C m => by simp [off _ m])
    simp only [List.filter_cons,x,y,Bool.not_true,Bool.false_eq_true,ite_false,z] at f
    exact f
  have b : united (meeting a e)=join X Y := by
    funext w;apply Bool.eq_iff_iff.mpr
    rw [united_spec,join,Bool.or_eq_true]
    constructor
    · rintro ⟨C,m,c⟩
      have f := p₁.mem_iff.mp m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at f
      rcases f with rfl|rfl
      · exact .inl c
      · exact .inr c
    · intro f
      rcases f with j|j
      · exact ⟨X,p₁.mem_iff.mpr (.head _),j⟩
      · exact ⟨Y,p₁.mem_iff.mpr (.tail _ (.head _)),j⟩
  refine ⟨X,Y,others a e,(q.trans (List.Perm.cons _ (List.Perm.cons _ p₂.symm))),
    px,x₂,y₁,py,fun C m => free _ (p₂.mem_iff.mp m),?_⟩
  rw [fuse,b]

end Offline2087.Growth
