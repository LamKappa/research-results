import Word3.RankColumnRun

/-! For a fixed frame, scatter the target type and every pair histogram
column into the same physical record array. The type alphabet is fixed
before the input size and every emission has its own run and charge. -/
namespace Word3.Rank.Deploy.Job
open Word3.Ram CellRam
variable {p k a b c f s w K reserve j time r : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m source origin I : Store}
variable {z : Frame J.dim (k+k)} {P : Plan p J.dim a (b+c)} {engine : Code}

def generate (k : ℕ) (engine : Code) (t : Column p k) : Code :=
  t.elim .skip (emitType k engine)

theorem generate_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (types : J.typed z m) (t : Column p k) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P)
    (safe : Word3.Ram.Fits w m) :
    ∃ out cost, Run I r s w (generate k engine t) m out cost ∧
      cost ≤ J.maskPrice + time + 1 ∧ J.Protected a m out ∧ J.supplied P z K t out := by
  cases t with
  | none =>
    exact ⟨m,1,.skip,by omega,
      ⟨⟨⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,
      types⟩
  | some t => exact emit_run valid cap ha trial ptr types t h6 emit safe

def scatterColumns (k : ℕ) (engine : Code) : List (Column p k) → Code
  | [] => .skip
  | t::ts => .seq (generate k engine t) (.seq (columnCode k t) (scatterColumns k engine ts))

def columnPrice (J : Job p k) (a time : ℕ) := J.maskPrice + time + J.columnTime a + 3

theorem scatterColumns_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (types : J.typed z m) (ts : List (Column p k)) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P)
    (safe : Word3.Ram.Fits w m) :
    ∃ out cost, Run I r s w (scatterColumns k engine ts) m out cost ∧
      cost ≤ ts.length * J.columnPrice a time + 1 ∧ J.stored m out ∧
      ∀ t, t ∈ ts ∨ J.Filled P z t m → J.Filled P z t out := by
  induction ts generalizing m with
  | nil =>
    refine ⟨m,1,.skip,by simp,⟨⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩,?_⟩
    intro t h
    simpa using h
  | cons t ts ih =>
    have reg := cap.reg
    obtain ⟨u,tu,ru,cu,hu,read⟩ := generate_run valid cap ha trial ptr types t h6 emit safe
    have stu := trial.move valid reg (hu.saved.shield reg)
    obtain ⟨v,rv,hv,fv,ty,keep⟩ :=
      column_run I r valid cap ha stu.fixed stu.offsets (hu.saved.ptr reg ptr)
        stu.counts.hsize read (ru.safe safe)
    have same := hu.saved.trans fv
    obtain ⟨out,to',ro,co,fo,filled⟩ :=
      ih (trial.move valid reg (same.shield reg)) (same.ptr reg ptr) (ty (hu.typed types))
        (rv.safe (ru.safe safe))
    refine ⟨_,_,.seq ru (.seq rv ro),?_,same.trans fo,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      unfold columnPrice at *
      omega
    intro t' h
    apply filled
    by_cases he : t' = t
    · exact Or.inr (he.symm ▸ hv)
    rcases h with h|h
    · exact Or.inl ((List.mem_cons.mp h).resolve_left he)
    exact Or.inr (keep _ he (h.protected hu))

def columns (p k : ℕ) [Fact p.Prime] : List (Column p k) :=
  none :: (Terms.pairEnum p k).list.map some

theorem columns_mem (t : Column p k) : t ∈ columns p k := by
  cases t with
  | none => exact List.mem_cons_self
  | some t => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,(Terms.pairEnum p k).all t,rfl⟩)

theorem columns_length (p k : ℕ) [Fact p.Prime] :
    (columns p k).length = stride p k := by
  rw [columns,List.length_cons,List.length_map,(Terms.pairEnum p k).size,pair_type_count,
    stride,pairs,choices,Nat.add_comm]

end Word3.Rank.Deploy.Job
