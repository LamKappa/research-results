import Candidate.Offline2087.Chapters

namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type}

def prize (vs : List V) (p : V → Rat) (o : V) (g : Graph V) [DecidableEq V] :=
  gain vs p (o::vertices g)

theorem quotient {o : V} {g b : Graph V} (h : attached [o] (g++b)) :
    attached (o::vertices g) b := by
  intro f s c
  have same : ConstantOn f (g++b) := by
    intro e t
    rcases List.mem_append.mp t with k|k
    · rw [s e.1 (.tail _ (endpoints g _ k).1),s e.2 (.tail _ (endpoints g _ k).2)]
    · exact c e k
  exact fun e t => h f (fun i m => s i (by rw [List.mem_singleton.mp m];exact .head _))
    same e (List.mem_append_right _ t)

theorem subtract_common {o : V} {g b c : Graph V}
    (u : attached [o] g) (v : attached [o] c)
    (cover : c ⊆ g++b) (fromC : b ⊆ c) :
    attached [o] (g++b) := by
  intro f t h e m
  rcases List.mem_append.mp m with a|a
  · exact u f t (fun _ k => h _ (List.mem_append_left _ k)) e a
  · exact v f t (fun _ k => h _ (cover k)) e (fromC a)

variable [DecidableEq V]
def extra (g c : Graph V) := c.filter fun e => decide (e ∉ g)
def extend (g c : Graph V) := g++extra g c
theorem extra_attached {o : V} {g c : Graph V}
    (u : attached [o] g) (v : attached [o] c) :
    attached [o] (extend g c) := by
  apply subtract_common u v
  · intro e m
    by_cases t : e ∈ g
    · exact List.mem_append_left _ t
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,decide_eq_true t⟩)
  · exact fun _ h => (List.mem_filter.mp h).1

def useTwo (vs : List V) (d : Space V) (p : V → Rat) (o : V) (Q : Rat) (g c : Graph V) :=
  let w := extra g c
  let stages := collect (o::vertices g) (w++w)
  interpolate vs d p o Q (g++g) stages.flatten

variable {vs : List V} {p : V → Rat} {d : Space V} {o : V}
    {D Q θ : Rat} {g c : Graph V}

theorem gain_extend (n : ∀ v ∈ vs, 0 ≤ p v) (u : attached [o] g) (v : attached [o] c) :
    let b := extra g c
    let l := (collect (o::vertices g) (b++b)).flatten
    prize vs p o (extend g c) ≤ prize vs p o g+
      gain vs (newGain p (o::vertices g)) (sources l) := by
  let b := extra g c
  have t := collect_spec (pack_double (quotient (extra_attached u v)))
  unfold prize
  dsimp only
  rw [←gain_union]
  apply gain_le n
  intro x _ h
  rcases List.mem_cons.mp h with rfl|k
  · exact List.mem_append_left _ (.head _)
  · obtain ⟨e,m,r⟩ := (vertex_iff _ _).mp k
    rcases List.mem_append.mp m with a|a
    · exact List.mem_append_left _ (.tail _ ((vertex_iff ..).mpr ⟨e,a,r⟩))
    · have z := t.seen x ((vertex_iff ..).mpr ⟨e,List.mem_append_left b a,r⟩)
      exact List.mem_append.mpr z

theorem use_two (full : ∀ v, v ∈ vs) (n : ∀ v ∈ vs, 0 ≤ p v)
    (dia : Diameter d D) (u : attached [o] g) (v : attached [o] c)
    (lo : 0 < θ) (hi : θ ≤ 1)
    (target : Q ≤ (1-θ)*prize vs p o g + θ*prize vs p o (extend g c)) :
    Succeeds vs d p o Q
      (2*((1-θ)*sumOn g (fare d)+θ*sumOn (extend g c) (fare d))+4*D)
      (useTwo vs d p o Q g c) := by
  let b := extra g c
  let l := (collect (o::vertices g) (b++b)).flatten
  have t := collect_spec (pack_double (quotient (extra_attached u v)))
  have s : Q ≤ gain vs p (o::vertices g) + θ*gain vs (newGain p (o::vertices g)) (sources l) := by
    have e : prize vs p o (extend g c) ≤ prize vs p o g +
        gain vs (newGain p (o::vertices g)) (sources l) := gain_extend n u v
    have z := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt lo)
    change Q ≤ prize vs p o g+_
    grind
  have head : o::vertices g ⊆ o::vertices (g++g) := by
    intro x m
    rcases List.mem_cons.mp m with rfl|k
    · exact .head _
    · exact .tail _ (vertices_monotone (fun _ a => List.mem_append_left _ a) k)
  have route := capture full n dia (pack_double u) (.head _) head t.legs lo hi s
  have a : sumOn l (fare d)=sumOn (b++b) (fare d) := t.bill (fare d) d.symm
  have eq : sumOn (g++g) (fare d)+θ*sumOn l (fare d)+4*D =
      2*((1-θ)*sumOn g (fare d)+θ*sumOn (extend g c) (fare d))+4*D := by
    rw [a,extend,sum_append,sum_append,sum_append]
    unfold b;grind
  rw [←eq]
  exact route

theorem between {L H : Rat} (q : L < Q) (k : Q ≤ H) :
    let t := (Q-L)/(H-L)
    0 < t ∧ t ≤ 1 ∧ (1-t)*L+t*H=Q := by
  let t := (Q-L)/(H-L)
  have p : 0 < H-L := by grind
  have a : t*(H-L)=Q-L := Rat.div_mul_cancel (Rat.ne_of_gt p)
  change 0 < t ∧ t ≤ 1 ∧ (1-t)*L+t*H=Q
  exact ⟨(Rat.mul_lt_mul_right p).mp (by rw [a,Rat.zero_mul];grind),
    Rat.le_of_mul_le_mul_right (by rw [a,Rat.one_mul];grind) p,by grind⟩

end Offline2087.Quota
