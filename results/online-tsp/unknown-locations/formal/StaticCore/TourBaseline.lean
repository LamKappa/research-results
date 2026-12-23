import StaticCore.Peeling
namespace OnlineRTSP.Network

variable {V : Type} [DecidableEq V] {all vs : List V} {l g : Graph V} {x : Edge V → Rat}

theorem pairing_le_half (d : Space V) (pool : ∀ i, i ∈ all) (full : all.Nodup)
    (edges : l.Nodup) (cut : CutPoint vs l x) {r : V} (root : r ∈ vs) (s : Local vs g) :
    ∃ M, Pairing g M ∧ sumOn M (fare d) ≤ pay l x (fare d)/2 := by
  obtain ⟨q,v,c⟩ := parity_half (w:=fare d) pool full edges cut s root root (fun _ _ => d.pos ..)
  obtain ⟨a,⟨n,b⟩,cost⟩ := match_from_edges d (l.filter q)
  have eq (i) : odd i (l.filter q)=odd i g := by
    have h := v i
    rw [odd_join,endsOdd] at h
    grind
  refine ⟨a,⟨n,?_⟩,Rat.le_trans cost c⟩
  intro i;rw [b,eq]

def MinPairs (d : Space V) (g M : Graph V) :=
  Pairing g M ∧ ∀ Q, Pairing g Q → sumOn M (fare d) ≤ sumOn Q (fare d)

def chOrder (vs : List V) (r : V) (d : Space V) (M : Graph V) :=
  recordFirst (vs.erase r) (pathOf r (spanning vs r (fare d)++M))

theorem ch_shortcut (d : Space V) {r : V} (root : r ∈ vs) (nd : vs.Nodup)
    {M : Graph V} (matchOk : Pairing (spanning vs r (fare d)) M) :
    (chOrder vs r d M).Perm (vs.erase r) ∧
    via d r r (chOrder vs r d M) ≤ sumOn (spanning vs r (fare d)) (fare d)+sumOn M (fare d) := by
  let tr := spanning vs r (fare d)
  have ⟨loc,spans,_⟩ := spanning_valid nd root (fare d)
  have ev : even (tr++M) := by
    intro i;rw [odd_join,pairing_parity matchOk];simp [tr]
  obtain ⟨closed,_,_,price⟩ :=
    euler_walk (local_union loc (pair_local matchOk loc)) (covered_union spans) (even_loop r ev)
  have visit : vs.erase r ⊆ pathOf r (tr++M) := by
    intro i m
    have mem := closed.includes i (List.mem_of_mem_erase m)
    exact (List.mem_cons.mp mem).resolve_left (Join.gone nd root i m)
  have p := record_route d r r (nd.erase _) visit closed.ends
  refine ⟨p.1,Rat.le_trans p.2 ?_⟩
  rw [length,price (fare d) d.symm,sum_append]
  exact Rat.le_refl

theorem ch_lp (d : Space V) {r : V} (root : r ∈ vs) (nd : vs.Nodup)
    (pool : ∀ i, i ∈ all) (full : all.Nodup)
    {M : Graph V} (optimal : MinPairs d (spanning vs r (fare d)) M)
    (edges : l.Nodup) (cut : CutPoint vs l x) :
    (chOrder vs r d M).Perm (vs.erase r) ∧
      via d r r (chOrder vs r d M) ≤ 3/2*pay l x (fare d) := by
  obtain ⟨p,h⟩ := ch_shortcut d root nd optimal.1
  have a := tree_from_lp cut (r:=r) (roots:=[r]) (.head _) (by simpa) nd
    (w:=fare d) (fun _ _ => d.pos ..)
  obtain ⟨u,m,b⟩ := pairing_le_half d pool full edges cut root (spanning_valid nd root _).1
  have q := optimal.2 u m
  unfold spanning at h
  exact ⟨p,by grind⟩

theorem exists_order_lp (d : Space V) {r : V} (root : r ∈ vs) (nd : vs.Nodup)
    (pool : ∀ i, i ∈ all) (full : all.Nodup)
    (edges : l.Nodup) (cut : CutPoint vs l x) :
    ∃ path, path.Perm (vs.erase r) ∧ via d r r path ≤ 3/2*pay l x (fare d) := by
  obtain ⟨M,m,b⟩ := pairing_le_half d pool full edges cut root (spanning_valid nd root (fare d)).1
  obtain ⟨p,h⟩ := ch_shortcut d root nd m
  have a := tree_from_lp cut (r:=r) (roots:=[r]) (.head _) (by simpa) nd
    (w:=fare d) (fun _ _ => d.pos ..)
  unfold spanning at h
  exact ⟨_,p,by grind⟩

omit [DecidableEq V] in
theorem sources (r u : V) (l : List V) : (moves r (l++[u])).map Prod.fst=r::l := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,moves,List.map_cons,ih]

omit [DecidableEq V] in
theorem cut_changes (c : V → Bool) (r : V) (l : List V) :
    0 ≤ boundary (moves r l) (fun _ => 1) c ∧
    (c r ≠ c (endpoint r l) → 1 ≤ boundary (moves r l) (fun _ => 1) c) ∧
    ((∃ i ∈ r::l, c i ≠ c r) → c r = c (endpoint r l) →
      2 ≤ boundary (moves r l) (fun _ => 1) c) := by
  induction l generalizing r with
  | nil =>
    change 0 ≤ (0:Rat) ∧ (c r≠c r → _) ∧ ((∃ i ∈ [r], c i≠c r) → _)
    have e : ¬∃ i ∈ [r], c i≠c r := by simp
    exact ⟨Rat.le_refl,fun z => False.elim (z rfl),fun v => False.elim (e v)⟩
  | cons i l ih =>
    obtain ⟨x,y,z⟩ := ih i
    rw [moves,endpoint]
    have eq : boundary ((r,i)::moves i l) (fun _ => 1) c =
        (if c r=c i then 0 else 1)+boundary (moves i l) (fun _ => 1) c := rfl
    rw [eq]
    refine ⟨by grind,by grind,?_⟩
    rintro ⟨j,m,ne⟩ h
    have v := (List.mem_cons.mp m).resolve_left (by grind)
    by_cases a : c r=c i
    · have := z ⟨j,v,by grind⟩ (by grind);grind
    · have := y (by grind);grind

omit [DecidableEq V] in
theorem cycle_relaxation {r : V} {path : List V} (order : (r::path).Perm vs) (nd : vs.Nodup) :
    (moves r (path++[r])).Nodup ∧ CutPoint vs (moves r (path++[r])) (fun _ => 1) := by
  have clean := order.nodup_iff.mpr nd
  have root := order.mem_iff.mp (List.mem_cons_self ..)
  have all : (path++[r]) ⊆ vs := by
    intro i m
    apply order.mem_iff.mp
    simp only [List.mem_append,List.mem_singleton] at m;grind
  have e : endpoint r (path++[r])=r := by rw [endpoint_join];rfl
  refine ⟨?_,moves_local root all,fun _ _ => by grind,?_⟩
  · have h : ((moves r (path++[r])).map Prod.fst).Nodup := by rw [sources];exact clean
    exact (List.pairwise_map.mp h).imp (fun u v => u (congrArg _ v))
  · intro c yes no
    apply (cut_changes c r (path++[r])).2.2 _ (by rw [e])
    obtain ⟨i,m,ci⟩ := yes
    obtain ⟨j,n,cj⟩ := no
    have q (u) (h : u ∈ vs) : u ∈ r::(path++[r]) := by
      have w := order.mem_iff.mpr h;grind
    cases eq : c r
    · exact ⟨i,q _ m,by grind⟩
    · exact ⟨j,q _ n,by grind⟩

theorem same_output (d : Space V) {r : V} (root : r ∈ vs) (nd : vs.Nodup)
    (pool : ∀ i, i ∈ all) (full : all.Nodup)
    {M : Graph V} (optimal : MinPairs d (spanning vs r (fare d)) M) :
    via d r r (chOrder vs r d M) ≤ 2*sumOn (spanning vs r (fare d)) (fare d) ∧
    ∀ path, (r::path).Perm vs → via d r r (chOrder vs r d M) ≤ 3/2*via d r r path := by
  have q := optimal.2 _ (match_from_edges d (spanning vs r (fare d))).choose_spec.1
  have e := (match_from_edges d (spanning vs r (fare d))).choose_spec.2
  refine ⟨by have := (ch_shortcut d root nd optimal.1).2;grind,?_⟩
  intro path ord
  have ⟨clean,cut⟩ := cycle_relaxation ord nd
  have b := (ch_lp d root nd pool full optimal clean cut).2
  simpa only [via,length,pay,Rat.one_mul] using b

end OnlineRTSP.Network
