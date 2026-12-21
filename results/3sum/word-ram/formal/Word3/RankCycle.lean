import Word3.RankTailExecute

/-! One dynamic loop for all phases. The test is the difference of the
requested and already-installed dimensions, both read from RAM. It is
recomputed after each call, including the last one. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam DotRam
variable {p k a b c f s w r n i y cost : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u I source : Store} {P : Plan p J.dim a (b+c)}

structure Point (J : Job p k) (source : Store) (f b c : ℕ)
    (P : Plan p J.dim a (b+c)) (y : ℕ) (m : Store) : Prop where
  prior : J.unchanged source m
  phase : m (header k+12) = f
  state : J.State b c P m
  cache : J.CachedP P y m

theorem Point.move (h : J.Point source f b c P y m) (valid : J.Valid)
    (reg : J.Regions s w) (same : J.intact m u) : J.Point source f b c P y u := by
  have old := same.2.control reg
  exact ⟨h.prior.trans old.1,(old.2 _ (Or.inl rfl)).trans h.phase,
    same.2.state valid reg h.state,
    (same.1 11 (by decide) (by decide)).trans h.cache.1,
    (same.1 12 (by decide) (by decide)).trans h.cache.2.1,
    (same.1 13 (by decide) (by decide)).trans h.cache.2.2⟩

def gap (k f : ℕ) : Code := .atom (.bin 4 .sub (header k+4+f) (header k+8+f))

def cycle (k f : ℕ) (part : Code) : Code :=
  .seq (gap k f) (.loop 4 (.seq part (gap k f)))

def cycleTime (n cost : ℕ) := n*(cost+21)+20

structure Cycle (J : Job p k) (I : Store) (r s w f n : ℕ)
    (part : Code) (cost : ℕ) (atIndex : ℕ → Store → Prop) : Prop where
  region : J.Regions s w
  index : f < 3
  endIndex : ∀ i m, atIndex i m → m (header k+4+f) = n
  indexRead : ∀ i m, atIndex i m → m (header k+8+f) = i
  move : ∀ i m u, atIndex i m → J.intact m u → atIndex i u
  step : ∀ i < n, ∀ m, atIndex i m → Word3.Ram.Fits w m →
    ∃ out t, Run I r s w part m out t ∧ t ≤ cost ∧ atIndex (i+1) out

variable {part : Code} {atIndex : ℕ → Store → Prop}

theorem Cycle.gap_run (h : J.Cycle I r s w f n part cost atIndex)
    (hi : i ≤ n) (ready : atIndex i m) (fit : Word3.Ram.Fits w m) :
    ∃ u, Run I r s w (gap k f) m u 16 ∧ atIndex i u ∧ u 4 = ↑(n-i) := by
  have reg := h.region.order
  have hf := h.index
  have hn := h.endIndex i m ready
  have hc := h.indexRead i m ready
  have hw := fit (header k+4+f)
  rw [hn,Int.natAbs_natCast] at hw
  have rr : Run I r s w (gap k f) m (set m 4 (↑(n-i) : ℤ)) 16 :=
    atom_value (i := .bin 4 .sub (header k+4+f) (header k+8+f)) (z := ↑(n-i))
      (by simp [Instr.access];omega) (by rw [Instr.value,hn,hc,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  exact ⟨_,rr,h.move _ _ _ ready ⟨fun _ hl _ => set_ne _ _ (by omega),
    fun _ hu => set_ne _ _ (by unfold static at hu;omega)⟩,set_same _ _ _⟩

theorem Cycle.loop_run (h : J.Cycle I r s w f n part cost atIndex)
    (t : ℕ) (hi : i+t = n) (ready : atIndex i m) (fit : Word3.Ram.Fits w m)
    (remainder : m 4 = ↑t) :
    ∃ out time, Run I r s w (.loop 4 (.seq part (gap k f))) m out time ∧
      time ≤ t*(cost+21)+3 ∧ atIndex n out := by
  have reg := h.region.order
  induction t generalizing i m with
  | zero =>
    have he : i = n := hi
    exact ⟨m,3,.stop (by omega) (by simpa using remainder),by simp,he ▸ ready⟩
  | succ t ih =>
    obtain ⟨u,t₁,ru,tu,hu⟩ := h.step i (by omega) m ready fit
    obtain ⟨v,rv,hv,h4⟩ := h.gap_run (by omega) hu (ru.safe fit)
    obtain ⟨out,t₂,ro,to',ho⟩ := ih (by omega) hv (rv.safe (ru.safe fit))
      (by rw [h4,show n-(i+1)=t by omega])
    refine ⟨_,_,.next (by omega) (by rw [remainder];omega) (.seq ru rv) ro,?_,ho⟩
    rw [Nat.succ_mul]
    omega

theorem Cycle.run (h : J.Cycle I r s w f n part cost atIndex)
    (ready : atIndex 0 m) (fit : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (cycle k f part) m out t ∧
      t ≤ cycleTime n cost ∧ atIndex n out := by
  obtain ⟨u,ru,hu,h4⟩ := h.gap_run (Nat.zero_le _) ready fit
  obtain ⟨out,t,ro,cost,ho⟩ := h.loop_run n (Nat.zero_add _) hu (ru.safe fit) h4
  exact ⟨_,_,.seq ru ro,by unfold cycleTime;omega,ho⟩

end Word3.Rank.Deploy.Job
