import Candidate.QuoteChoices
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable [DecidableEq V] {K : Rat} {N M : Nat}

def covers (P : Rules V) (X : List V) (w : Series V) :=
  (placements w).all (fun m => decide (m.2 ∈ X)) &&
    X.all (fun x => decide ((false,x) ∈ placements w) ||
      (!P.required x && decide ((true,x) ∈ placements w)))

theorem covers_correct : covers P X w=true ↔ Visits P X w := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_,?_⟩
    · intro x m
      rcases b x m with z|⟨_,z⟩
      · exact ⟨_,z⟩
      · exact ⟨_,z⟩
    · intro x m h;exact (b x m).resolve_right (by intro u;rw [u.1] at h;contradiction)
  · intro h
    refine ⟨h.stays,?_⟩
    intro x m
    cases e : P.required x with
    | true => exact .inl (h.must x m e)
    | false =>
      obtain ⟨b,k⟩ := h.full x m
      cases b
      · exact .inl k
      · exact .inr ⟨rfl,k⟩

def seedRows (P : Rules V) (X : List V) (k M : Nat) :=
  (((listsFrom (coordinates X) k).map (broaden P X)).filter (covers P X)).flatMap
    (fun w => (quotes P w M X).map (Prod.mk w))

theorem seed_good (P : Rules V) (X : List V) (k M : Nat) : Sound P X (seedRows P X k M) := by
  intro r m
  obtain ⟨l,k,v⟩ := List.mem_flatMap.mp m
  obtain ⟨p,c,rfl⟩ := List.mem_map.mp v
  exact ⟨covers_correct.mp (List.mem_filter.mp k).2,issued _ _ _ _ _ c⟩

theorem seed_hit (nd : X.Nodup) (light : Geo.Light P.space X K) (pos : 0 ≤ K)
    (grid : 0<P.grid) (limit : Limited P X M) (law : Legal P X p) (size : p.1.length≤k) :
    Simulates P X p (2*K*Geo.diameter P.space X) (seedRows P X k M) := by
  rcases p with ⟨w,r⟩
  let candidate := broaden P X (signature w)
  have approx := direct_better nd light pos grid law
  have l : (signature w) ∈ listsFrom (coordinates X) k :=
    listsFrom_spec.mpr ⟨law.route.ports,by rw [portSize];exact size⟩
  have open0 : candidate ∈ ((listsFrom (coordinates X) k).map (broaden P X)).filter (covers P X) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,l,rfl⟩,covers_correct.mpr approx.legal.route⟩
  obtain ⟨t,m,eq,reward⟩ := fees_preserved approx.legal.choices limit
  have inTable : (candidate,t) ∈ seedRows P X k M :=
    List.mem_flatMap.mpr ⟨_,open0,List.mem_map.mpr ⟨_,m,rfl⟩⟩
  refine ⟨_,inTable,approx.keep (seed_good P X k M _ inTable) ?_ reward⟩
  have f : costs t=costs r := eq
  unfold costs at f
  simp only [scoreKey,Prod.mk.injEq]
  exact ⟨rfl,rfl,rfl,rfl,Prod.mk.inj f⟩
end OnlineRTSP.Route
