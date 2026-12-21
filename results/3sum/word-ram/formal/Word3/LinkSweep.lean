import Word3.LinkMatch

/-! The request loop decrements a count stored in word 18. The cost
includes its counter test, subtraction, copy and back edge. Processing
the requests in reverse physical order preserves every additive tally. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def sweep (body : Code) := Code.loop 18 (.seq (tmp.dec 18) body)

def loopTime (N : ℕ) (pay : ℕ → ℕ) := 3 + ((List.range N).map (fun i => pay i + 72)).sum

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop) (used : V → ℕ)

def steady (P : Store → Prop) : Prop :=
  ∀ m n, P m → (∀ i ≥ 16, i ≠ 18 → n i = m i) → P n

def Body (D : Device) (body : Code) (i fee debit : ℕ) (effect : V) : Prop :=
  ∀ v m, Fits D.limit m → P v m → m 18 = (i:ℤ) → used v + debit ≤ D.limit →
    Achieves D body m fee fun y => P (v+effect) y ∧ y 18 = (i:ℤ)

theorem sweep_run (body : Code) (pay debit : ℕ → ℕ) (effect : ℕ → V)
    (hw : 18 < D.words) (steadyP : ∀ v, steady (P v))
    (consume : ∀ i < N, ∀ v, used (v+effect i) ≤ used v + debit i)
    (step : ∀ i < N, Body P used D body i (pay i) (debit i) (effect i))
    (v : V) (fit : Fits D.limit m) (live : P v m)
    (budget : used v + ((List.range N).map debit).sum ≤ D.limit)
    (hv : m 18 = (N:ℤ)) :
    Achieves D (sweep body) m (loopTime N pay) fun y =>
      P (v+((List.range N).map effect).sum) y ∧ y 18 = 0 ∧ Fits D.limit y := by
  induction N generalizing m v with
  | zero =>
    have hz : m 18 = 0 := hv
    exact ⟨_,_,.stop hw hz,by simp [loopTime],by simpa using live,hz,fit⟩
  | succ i ih =>
    have hi := fit 18
    rw [hv,Int.natAbs_natCast] at hi
    have hd := tmp.dec_ok (i:=18) hw (.inr (by decide))
      (by simp [tmp,Temp.span];omega) hv hi
    obtain ⟨x,t1,r1,h1,fx⟩ := hd.exec
    have hx : x 18 = i := (fx 18 (.inr (by decide))).trans (set_same ..)
    have lp : P v x := steadyP v _ _ live fun j hj hj' =>
      (fx j (.inr hj)).trans (set_ne _ _ hj')
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at budget
    obtain ⟨y,t2,r2,h2,py,hy⟩ :=
      step i (Nat.lt_succ_self _) v x (r1.safe fit) lp hx (by omega)
    have hc := consume i (Nat.lt_succ_self _) v
    obtain ⟨u,t3,r3,h3,pu,hu,fu⟩ :=
      ih (fun j hj => consume j (by omega)) (fun j hj => step j (by omega))
        _ (r2.safe (r1.safe fit)) py (by omega) hy
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      add_comm _ (effect i),←add_assoc]
    refine ⟨_,_,.next hw (by omega) (.seq r1 r2) r3,?_,pu,hu,fu⟩
    unfold loopTime at h3 ⊢
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem loopTime_cost (N : ℕ) (fee : ℕ) :
    loopTime N (fun _ => fee) = 3+(fee+72)*N := by
  rw [loopTime,map_sum_const,List.length_range]

end Word3.Probe.Link
