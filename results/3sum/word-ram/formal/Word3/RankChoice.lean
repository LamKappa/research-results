import Word3.RankSeed

/-! Uniform charged search for a row. The last two instruction trees
are required to implement their score only on candidates that actually
reach that gate. The state on entry fixes all positions and the prefix
for every call made by this loop. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam FieldRam
variable {p k a b c a' b' f s w r j y z : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a (b+c)} {m u I source : Store}

abbrev Idx (J : Job p k) := Index p J.dim (2*k)
abbrev ordinal (J : Job p k) := atRow p J.dim (2*k)
abbrev menuRow (J : Job p k) := menu p J.dim (2*k)

def Implements (J : Job p k) (source I : Store) (r s w : ℕ) (b c : ℕ)
    (P : Plan p J.dim a (b+c)) (f : ℕ) (e : Evaluation)
    (T : Test J.Idx) (mask : J.Idx → Prop) : Prop :=
  ∀ j < J.H, mask (J.ordinal j) → ∀ u, J.unchanged source u → J.State b c P u →
    u (header k+12) = f → u 6 = j → Word3.Ram.Fits w u →
      J.score I r s w e j (T.value (J.ordinal j)) u

def tree (J : Job p k) (B C : Evaluation) : Stages := ⟨first p J.n,B,C⟩

def search (J : Job p k) (R : Checks J.Idx) (B C : Evaluation) :=
  Code.seq (block (kickoff k)) (scan R (J.tree B C))

def searchTicks (J : Job p k) (y z : ℕ) :=
  J.H * ((first p J.n).price 0 + 406 + y + z) + 107

structure Pay (J : Job p k) (R : Checks J.Idx) (B C : Evaluation) (y z : ℕ) : Prop where
  left : ∀ j < J.H, R.first.Pass (J.ordinal j) → B.price j ≤ y
  right : ∀ j < J.H, R.Reached (J.ordinal j) → C.price j ≤ z

structure Winner (J : Job p k) (R : Checks J.Idx) (m u : Store) (j : ℕ) : Prop where
  bound : j < J.H
  chosen : J.ordinal j = chooseIndex p J.dim (2*k) R
  position : u 6 = j
  memory : J.locked m u
  scores : Cached u (R.first.value (J.ordinal j)) (R.second.value (J.ordinal j))
    (R.third.value (J.ordinal j))

variable {R : Checks J.Idx} {B C : Evaluation}

theorem Winner.row (h : J.Winner R m u j) : J.row j = chooseRow p J.dim (2*k) R :=
  congrArg J.menuRow h.chosen

theorem Pay.bound (price : J.Pay R B C y z) (origin : Store) :
    whole (menuContext p J.dim (2*k) R (J.resident origin)) (J.tree B C) + 104 ≤
      J.searchTicks y z := by
  let D := menuContext p J.dim (2*k) R (J.resident origin)
  let v := (first p J.n).price 0 + 406 + y + z
  have step (i : ℕ) (hi : i ∈ Finset.range J.H) : payable D (J.tree B C) i ≤ v := by
    have h := Finset.mem_range.mp hi
    have hb : (if R.first.Pass (J.ordinal i) then B.price i else 0) ≤ y := by
      split
      · exact price.left i h (by assumption)
      · exact Nat.zero_le _
    have hc : (if R.first.Pass (J.ordinal i) ∧ R.second.Pass (J.ordinal i)
        then C.price i else 0) ≤ z := by
      split
      · exact price.right i h (by assumption)
      · exact Nat.zero_le _
    exact Nat.add_le_add (Nat.add_le_add_left hb _) hc
  have h := Finset.sum_le_sum step
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  change (∑ i ∈ Finset.range J.H, payable D (J.tree B C) i) + 3 + 104 ≤ J.H*v + 107
  omega

theorem Implements.checked {T : Test J.Idx} {mask : J.Idx → Prop} {e : Evaluation}
    (run : J.Implements source I r s w b c P f e T mask)
    (valid : J.Valid) (fit : J.Amount s w) (hm : J.State b c P m)
    (phase : m (header k+12) = f) (prior : J.unchanged source m) :
    CheckedEvaluates (menuContext p J.dim (2*k) R (J.resident m)) I r s w e T mask := by
  intro j hj hmask u hu header
  have reg := fit.toFits.regions valid
  have he : J.locked m u := header.data
  have ht := ((he.control reg).2 _ (Or.inl rfl)).trans phase
  have saved := prior.trans (he.control reg).1
  obtain ⟨out,time,rr,hc,read,frame⟩ :=
    run j hj hmask u saved (he.state valid reg hm) ht header.curr hu
  exact ⟨_,_,rr,hc,read,he.trans frame.2,frame.1⟩

theorem search_run (prior : J.unchanged source m) (valid : J.Valid) (fit : J.Amount s w) (state : J.State b c P m)
    (phase : m (header k+12) = f) (hm : Word3.Ram.Fits w m)
    (cache : Cached m R.first.before R.second.before R.third.before)
    (sound : R.Sound) (space : Space (menuContext p J.dim (2*k) R (J.resident m)) s w)
    (Q : J.Idx → Plan p J.dim a' b')
    (href : ∀ i, P.Refines (Q i) (J.menuRow i))
    (hscore : ∀ i, R.first.value i = J.D.collision (Q i))
    (evB : J.Implements source I r s w b c P f B R.second R.first.Pass)
    (evC : J.Implements source I r s w b c P f C R.third R.Reached)
    (cost : J.Pay R B C y z) :
    ∃ out t j, Run I r s w (J.search R B C) m out t ∧ t ≤ J.searchTicks y z ∧
      J.Winner R m out j := by
  have reg := fit.toFits.regions valid
  obtain ⟨u,ru,hu⟩ := kickoff_run I r reg R state.fixed.saved.height cache hm
  have ev : CheckedEvaluations (menuContext p J.dim (2*k) R (J.resident m))
      I r s w (J.tree B C) := by
    refine ⟨checked_score valid fit state phase ?_,evB.checked valid fit state phase prior,
      evC.checked valid fit state phase prior⟩
    intro j hj _ v hv _ h6 _
    change J.score I r s w (first p J.n) j (R.first.value (J.ordinal j)) v
    rw [hscore]
    exact first_run I r valid fit hv h6 hj (href _)
  obtain ⟨out,t,j,run,ht,hj,he,done,_⟩ :=
    checked_menu_run sound ev space (ru.safe hm) hu
  refine ⟨_,_,j,.seq ru run,?_,hj,he,done.index,done.data,done_cache done⟩
  exact (le_of_eq (by omega : 103+t+1=t+104)).trans
    ((Nat.add_le_add_right ht _).trans (cost.bound m))

theorem bucket_impl (valid : J.Valid) (fit : J.Amount s w) (T : Test J.Idx)
    (mask : J.Idx → Prop) (Q : J.Idx → Plan p J.dim a' b')
    (href : ∀ i, P.Refines (Q i) (J.menuRow i))
    (hscore : ∀ i, T.value i = J.D.bucket (Q i) k) :
    J.Implements source I r s w b c P f (second p k J.n J.dim) T mask := by
  intro j hj _ u _ state _ h6 _
  rw [hscore]
  exact second_run I r valid fit state h6 hj (href _)

end Word3.Rank.Deploy.Job
