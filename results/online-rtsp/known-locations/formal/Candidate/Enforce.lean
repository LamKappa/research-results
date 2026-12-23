import Candidate.Readings
namespace OnlineRTSP.Deterministic

def balanced (z : Record16) (p : Cash) (c : Halves) (i : Index) :=
  c.length i false ≤ 3/2*z.masses 3 ∧ c.length i true ≤ 3/2*z.masses 3 ∧
  c.length i false+c.length i true=z.remain i ∧
  c.loss i false+c.loss i true=3/2*p.old i

/-- Links status coordinates to recorded observers, child actions and
    common prices. No failure of a vehicle comparison is assumed. -/
structure Readable (r : Request) (o : List Nat) (z : Record16) (p : Cash) (c : Halves) : Prop where
  order : Reachable r.menu.ask o
  earlier : z.y ≤ z.x
  prices : p.each (0 ≤ ·)
  old : total p.old ≤ z.F+z.sigma+(z.x-z.y)/2
  held : total p.reserve ≤ z.reserve
  cap : ∀ i, p.old i ≤ 2*z.remain i/3
  miss : ∀ i : Index, i.val < r.menu.ask → i.val ∉ o → 2*z.remain i/3 ≤ p.old i
  observed : ∀ i, p.live i ≤ p.old i
  children : ∀ i : Index, r.child = some i.val → balanced z p c i

/-- Semantic conditions needed for analytic failure inequalities. Conditions
    on the original nonempty sets and grid are separately checked by allowedTag. -/
def available (r : Request) (o : List Nat) : Ticket → Prop
  | .absent i => i.val < r.menu.ask ∧ i.val ∉ o
  | .child i => r.child = some i.val
  | .measured i _ => i.val ∈ o
  | .openAt t i _ q _ _ => i.val ∈ o ∧ 0 < q ∧ t ∈ priceTables
  | .stamp t i q u last => i.val ∈ o ∧ 0 < q ∧ t ∈ priceTables ∧
      0 ≤ u ∧ (last=true → o.getLast?=some i.val)
  | _ => True

def NoHit (z : Record16) (p : Cash) (c : Halves) (o : List Nat) (t : Ticket) :=
  ∀ a ∈ t.actions, willPass z p c o a ≠ true

variable {r : Request} {o : List Nat} {z : Record16} {p : Cash} {c : Halves}

theorem ticket_failure {t : Ticket} (active : available r o t)
    (info : Readable r o z p c) (h : NoHit z p c o t) :
    FailLine z p (t.forms o) := by
  have bounds := price_bounds z p
  cases t with
  | plain => exact rejected_line p (h _ (.head _))
  | oldBound =>
    refine ⟨_,.head _,?_⟩
    rw [bounds.1]
    have := info.old
    grind
  | reserveBound =>
    refine ⟨_,.head _,?_⟩
    rw [bounds.2.1]
    have := info.held
    grind
  | cap i =>
    refine ⟨_,.head _,?_⟩
    rw [bounds.2.2.1]
    have := info.cap i;grind
  | absent i =>
    obtain ⟨m,u⟩ := active
    refine ⟨_,.head _,?_⟩
    rw [fee_times,bounds.2.2.1]
    have := info.miss i m u;grind
  | liveCap i =>
    refine ⟨_,.head _,?_⟩
    rw [bounds.2.2.2]
    have := info.observed i;grind
  | child i =>
    obtain ⟨a,b,d,e⟩ := info.children i active
    exact miss_child a b d e (h _ (.head _)) (h _ (.tail _ (.head _)))
  | bulk f q =>
    apply missed_line
    rw [bulk_time,bulk_loss];exact h _ (.head _)
  | keep w s q => exact missed_keep (h _ (.head _))
  | mix w v n i q g f => exact missed_mix g info.prices.1 info.cap (h _ (.head _))
  | measured i q =>
    apply missed_line
    simp only [liveTrial,fee_times,fee_feature,valAt]
    exact h _ (.head _)
  | openAt a i j q f y =>
    obtain ⟨_,pos,legal⟩ := active
    exact miss_entry (read:=readAt o p i) y legal pos (h _ (.head _))
  | stamp a i q s last =>
    obtain ⟨m,pos,legal,sz,endAt⟩ := active
    have e := stamp_history info.order.1 z info.prices.2.1 i m last endAt
    have b := Rat.le_trans (subtotal_le (heard i.val o) p info.prices.1 info.observed) info.old
    exact miss_stamped legal pos sz info.earlier e (Rat.le_trans e b) (h _ (.head _))

theorem action_at {r : Request} {o : List Nat} {t : Ticket}
    (h : available r o t) {a : Action} (m : a ∈ t.actions) {i : Index} (s : a.stop=some i) :
    i.val ∈ o := by
  cases t <;> simp only [Ticket.actions,List.mem_cons,List.not_mem_nil,or_false] at m
  all_goals try contradiction
  all_goals try subst a
  all_goals try contradiction
  all_goals simp only [Action.stop,Option.some.injEq] at s
  all_goals simp only [available] at h
  all_goals grind [Action.stop]

end OnlineRTSP.Deterministic
