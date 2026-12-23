import Candidate.SailedBack
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}


def keepVisited (o : V) (H X : List V) :=
  X.filter (fun x => decide (x=o) || decide (x ∈ H))

theorem visited_iff : x ∈ keepVisited o H X ↔ x ∈ X ∧ (x=o ∨ x ∈ H) := by simp [keepVisited]

theorem cut_set (h : Geometry d pool o se s t K) (done H : List V) :
    let U := keepVisited o H (activePoints d pool se t o done)
    U.Nodup ∧ o ∈ U ∧ U ⊆ backbone d pool se t o :=
  ⟨(h.todos done).1.filter _,visited_iff.mpr ⟨(h.todos done).2.1,.inl rfl⟩,
    fun _ m => active_subset d pool se t o done (visited_iff.mp m).1⟩

theorem Sailed.waiting (a : Sailed d pool se s t o H q B r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool) (nn : 0 ≤ q) :
    WaitsFor (project d se t o) r o H
      (keepVisited o H (activePoints d pool se t o (Drive.done j.2.1))) (Drive.reads j) := by
  intro y m off
  obtain ⟨active,k⟩ := visited_iff.mp m
  have hit := k.resolve_left off
  rw [a.real] at active
  exact ⟨hit,must_return h full nn a.sub _ _ hit active off⟩

theorem Sailed.fully (a0 : Sailed d pool se s t o H q B r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (_hit : a ∈ labelList se t)
    (off : center d se t o a ∉ activePoints d pool se t o (Drive.done j.2.1)) :
    readyNow d pool se t a r (Drive.reads j (center d se t o a))=true := by
  apply ready_iff.mpr
  intro z m
  obtain ⟨p,e⟩ := cell_iff.mp m
  have pos := project_eq e o
  have done : z ∈ Drive.done j.2.1 := by
    apply Classical.byContradiction;intro no
    have v := (h.todos (Drive.done j.2.1)).2.2 z p no
    rw [pos] at v;contradiction
  rw [a0.real] at done
  have cap := paid_prior h full nn a0.sub _ _ done
  rw [pos] at cap;exact cap

theorem deletion_price (a0 : Sailed d pool se s t o (o::path) q B r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (covers : (o::k).Perm
      (keepVisited o (o::path) (activePoints d pool se t o (Drive.done j.2.1)))) :
    Route.removed (backbone d pool se t o) o (face d pool se t) path k ≤
      savedAll d pool se t o (o::path) (Drive.reads j) r := by
  have nd : (backbone d pool se t o).Nodup := h.nd.filter _
  rw [Route.removed,split_by_group h.assembly nd (fun _ e => e) _
    (by intro x _ e;simp [face,e])]
  apply sumOn_mono
  intro a m
  rw [ite_eq_left (h.assembly.on_back m),h.assembly.center_face m]
  have pos : 0 ≤ muAt d pool se t a := Price.nonnegative full (h.nd.filter _) _
  dsimp only [clearMass]
  split
  · rename_i e
    have notActive : center d se t o a ∉ activePoints d pool se t o (Drive.done j.2.1) :=
      fun p => e.2 (covers.symm.subset (visited_iff.mpr ⟨p,.inr e.1⟩))
    rw [ite_eq_left e.1,ite_eq_left (a0.fully h full nn m notActive)]
    exact Rat.le_refl
  · grind

end OnlineRTSP.Geo
