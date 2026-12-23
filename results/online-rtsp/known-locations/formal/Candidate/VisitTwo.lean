import Candidate.BranchMachine
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}


def touched (o : V) (a : Trip V) (x : V) := decide (x ∈ o::a.way)

theorem stable_visits (q : Recorded o o g a) : ConstantOn (touched o a) g := by
  intro e m
  rcases q.support _ m with v|⟨l,r⟩
  · have l : e.1 ∉ o::a.way := fun j => q.spent _ j _ v (.inl rfl)
    have r : e.2 ∉ o::a.way := fun j => q.spent _ j _ v (.inr rfl)
    simp [touched,l,r]
  · simp [touched,l,r]

theorem targets_seen (q : Recorded o o g a) (c : Covers later [o] g) :
    later ⊆ o::a.way := fun x m => of_decide_eq_true
      (c (touched o a) (by simp [touched]) (stable_visits q) x m)

theorem stable_union (q : Recorded o o g a) {r : V → Bool} (s : ConstantOn r a.left) :
    ConstantOn (fun x => touched o a x || r x) g := by
  intro e m
  have z := stable_visits q _ m
  rcases q.support _ m with v|⟨l,r⟩
  · dsimp only;rw [z,s _ v]
  · simp [touched,l,r]

theorem location (q : Recorded o o g a) (loc : Local vs g) : a.way ⊆ vs := by
  intro x m
  obtain ⟨e,k,n⟩ := q.original _ m
  obtain ⟨u,v⟩ := loc e k
  unfold incident at n;grind

theorem remaining_graph (q : Recorded o o g a) (loc : Local vs g) : Local vs a.left :=
  fun _ m => loc _ (q.sub m)

theorem circuit_even (o : V) (a : List V) : even (moves o (a++[o])) := by
  intro x;rw [←odd_at,flip_path,Route.via_endpoint];simp

theorem joined_even (p : even g) (q : even h) : even (g++h) :=
  fun x => by rw [odd_join,p x,q x];rfl

omit [DecidableEq V] in
theorem round_local (x : o ∈ vs) (sub : marks ⊆ vs) : Local vs (moves o (marks++[o])) := by
  apply moves_local x
  intro y e
  rcases List.mem_append.mp e with a|b
  · exact sub a
  · exact (List.mem_singleton.mp b).symm ▸ x

theorem seen_together (q : Recorded o o g a) (r : Recorded o o (moves o (marks++[o])++a.left) b)
    (cover : Covers need (o::marks) g) :
    ∀ x ∈ need, x ∈ o::a.way ∨ x ∈ o::b.way := by
  have f := stable_visits r
  have g0 : ConstantOn (touched o b) (moves o (marks++[o])) :=
    fun _ m => f _ (List.mem_append_left _ m)
  have h0 : ConstantOn (touched o b) a.left :=
    fun _ m => f _ (List.mem_append_right _ m)
  have pair := stable_union q h0
  have roots (x : V) (m : x ∈ o::marks) : (touched o a x || touched o b x)=true := by
    have eq := (unchanged _ g0).2 x (List.mem_append_left [o] m)
    rw [eq];simp [touched]
  intro x m
  have z := cover _ roots pair x m
  simpa only [Bool.or_eq_true,touched,decide_eq_true_eq] using z

end OnlineRTSP.Excursion
