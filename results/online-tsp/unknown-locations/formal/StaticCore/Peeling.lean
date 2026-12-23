import StaticCore.ParityBudget
namespace OnlineRTSP.Network
variable {V : Type} [DecidableEq V]

/-- A simple pairing on the vertices of odd degree in g. -/
def Pairing (g pairs : Graph V) :=
  (incidence pairs).Nodup ∧ ∀ v, v ∈ incidence pairs ↔ odd v g=true

omit [DecidableEq V] in
theorem endpoint_entry {g : Graph V} {e : Edge V} (m : e ∈ g) :
    e.1 ∈ incidence g ∧ e.2 ∈ incidence g :=
  ⟨List.mem_flatMap.mpr ⟨e,m,.head _⟩,List.mem_flatMap.mpr ⟨e,m,.tail _ (.head _)⟩⟩

theorem odd_is_inside {x : V} {vs : List V} {g : Graph V} (k : Local vs g) (h : odd x g=true) :
    x ∈ vs := by
  by_cases e : x ∈ vs
  · exact e
  have a : ∀ z ∈ g, ¬incident z x := by
    intro z m
    obtain ⟨i,j⟩ := k z m
    unfold incident;grind
  rw [isolated_even x a] at h;contradiction

theorem pair_local {vs : List V} {g l : Graph V} (h : Pairing g l) (k : Local vs g) :
    Local vs l := by
  intro e m
  have v := endpoint_entry m
  exact ⟨odd_is_inside k ((h.2 _).mp v.1),odd_is_inside k ((h.2 _).mp v.2)⟩

theorem pair_odd {xs : List V} (nd : xs.Nodup) (u : V) :
    Join.toggle xs (Join.point u)=true ↔ u ∈ xs := by
  induction xs with
  | nil => simp [Join.empty_toggle]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [Join.toggle_cons,List.mem_cons]
    have h := ih b
    by_cases e : i=u
    · subst i
      have k : Join.toggle l (Join.point u)=false := by grind
      rw [k];simp [Join.point]
    · have t : Join.point u i=false := by simp [Join.point,e]
      rw [t]
      simpa [Ne.symm e] using h

theorem pairing_parity {g l : Graph V} (h : Pairing g l) (i : V) : odd i l=odd i g := by
  rw [Bool.eq_iff_iff,←odd_at,←parity_of_incidence, pair_odd h.1,h.2]

theorem toggle_edge {g l : Graph V} {e : Edge V} {x y : V}
    (p : g.Perm (e::l)) (h : endsAt e x y) (u : V) :
    odd u g=(endsOdd u x y ^^ odd u l) := by
  rw [odd_perm p,odd]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,endsOdd,endsOdd,Bool.xor_comm (u==y) (u==x)]

/-- Follow unused edges until no edge remains at the current vertex.
    No assumption is needed on the parity of the initial graph. -/
theorem peel (d : Space V) (g : Graph V) (x : V) :
    ∃ y l, odd y l=false ∧ l.length ≤ g.length ∧
      (l.length=g.length → y=x) ∧
      d.d x y + sumOn l (fare d) ≤ sumOn g (fare d) ∧
      ∀ i, odd i g=(endsOdd i x y ^^ odd i l) := by
  suffices ∀ n, ∀ v (h : Graph V), h.length=n →
      ∃ y l, odd y l=false ∧ l.length ≤ h.length ∧
      (l.length=h.length → y=v) ∧
      d.d v y + sumOn l (fare d) ≤ sumOn h (fare d) ∧
      ∀ i, odd i h=(endsOdd i v y ^^ odd i l) from this _ x g rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v h cnt
    cases a : select v h with
    | none =>
      refine ⟨v,h,isolated_even _ (isolated a),Nat.le_refl _,fun _ => rfl,?_,?_⟩
      · rw [d.diag,Rat.zero_add];exact Rat.le_refl
      · intro i;simp [endsOdd]
    | some q =>
      obtain ⟨u,r⟩ := q
      obtain ⟨e,z,p⟩ := selected a
      have eq := p.length_eq;rw [List.length_cons] at eq
      obtain ⟨y,l,ng,sz,_,b,c⟩ := ih r.length (by omega) u r rfl
      refine ⟨y,l,ng,by omega,by omega,?_,?_⟩
      · have lens := sum_perm p (fare d)
        change sumOn h (fare d)=fare d e + sumOn r (fare d) at lens
        rw [end_cost (f:=fare d) d.symm z] at lens
        change sumOn h (fare d)=d.d v u+sumOn r (fare d) at lens
        have t := d.tri v u y;grind
      · intro i
        rw [toggle_edge p z,c i,endsOdd,endsOdd,endsOdd]
        generalize (i==v)=s
        generalize (i==u)=t
        generalize (i==y)=w
        generalize odd i l=b
        cases s <;> cases t <;> cases w <;> cases b <;> rfl

theorem match_from_edges (d : Space V) (g : Graph V) :
    ∃ a, Pairing g a ∧ sumOn a (fare d) ≤ sumOn g (fare d) := by
  classical
  suffices ∀ k, ∀ l : Graph V, l.length=k →
      ∃ a, Pairing l a ∧ sumOn a (fare d) ≤ sumOn l (fare d) from this _ g rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro l len
    by_cases u : ∃ x, odd x l=true
    · obtain ⟨x,p⟩ := u
      obtain ⟨y,r,z,sz,h,k,eq⟩ := peel d l x
      have different : y ≠ x := by
        intro e;subst y
        have q := eq x;rw [p,z,endsOdd] at q;simp at q
      have off : odd x r=false := by
        have e := eq x
        rw [p,endsOdd] at e
        grind
      have strict : r.length≠l.length := fun e => different (h e)
      obtain ⟨g,⟨nd,q⟩,small⟩ := ih r.length (by omega) r rfl
      refine ⟨(x,y)::g,⟨?_,?_⟩,?_⟩
      · change (x::y::incidence g).Nodup
        simp only [List.nodup_cons,List.mem_cons,q,off,z];grind
      · intro i
        change i ∈ x::y::incidence g ↔ _
        simp only [List.mem_cons,q,eq i,endsOdd]
        by_cases a : i=x
        · subst i;grind
        by_cases b : i=y
        · subst i;grind
        grind
      · change d.d x y+sumOn g (fare d) ≤ _
        grind
    · refine ⟨[],⟨List.nodup_nil,?_⟩,nn_sum (fun _ _ => d.pos ..)⟩
      intro i;exact ⟨by intro v;contradiction,fun h => False.elim (u ⟨i,h⟩)⟩

end OnlineRTSP.Network
