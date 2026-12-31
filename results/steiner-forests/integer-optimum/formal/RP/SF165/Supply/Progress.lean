import RP.SF165.Supply.Menu
import RP.SF167.SlimPath

/-! Prefix accounting uses the chosen realization of each original ID. A path
does not obtain a new price by relabelling old purchases. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H}

def groups (P : Prefix g a H) : ℕ := g.spread P.material H
def debit (u : I → ℚ) (P : Prefix g a H) : ℚ :=
  Cfg.phys*g.bill P.material - ∑ i ∈ P.claims, actual a u P.tag i
def charge (u : I → ℚ) (P Q : Prefix g a H) := debit u Q - debit u P
def joinsPaid (P Q : Prefix g a H) : ℚ := (groups P:ℚ)-(groups Q:ℚ)

structure Advance (P Q : Prefix g a H) (S : Finset I) (x y : V) : Prop where
  sub : P.material ⊆ Q.material
  keep : P.claims ⊆ Q.claims
  only : Q.claims ⊆ P.claims ∪ S
  path : g.walk Q.material x y
  fixed : ∀ i ∈ P.claims, Q.tag i=P.tag i

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Pinned.push (h : Pinned g H F x) (hw : g.walk G x y) (hsub : F ⊆ G) :
    Pinned g H G y := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,g.walk_trans (g.walk_symm hw) (g.lift_walk he hsub)⟩

omit [Fintype V] [DecidableEq V] in
theorem Advance.nil (P : Prefix g a H) (x : V) (S : Finset I) :
    Advance P P S x x := ⟨Subset.refl _,Subset.refl _,subset_union_left,g.walk_self _ _,fun _ _ => rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem Advance.pin (h : Advance P Q S x y) (hx : Pinned g H P.material x) :
    Pinned g H Q.material y := hx.push h.path h.sub

omit [Fintype V] [DecidableEq V] in
theorem Advance.next (h : Advance P Q S x y) (k : Advance Q R S y z) :
    Advance P R S x z := by
  refine ⟨h.sub.trans k.sub,h.keep.trans k.keep,
    k.only.trans (union_subset h.only subset_union_right),?_,fun i hi => (k.fixed i (h.keep hi)).trans (h.fixed i hi)⟩
  exact g.walk_trans (g.lift_walk h.path k.sub) k.path

omit [Fintype V] [DecidableEq V] in
theorem Advance.allow (h : Advance P Q S x y) (hs : S ⊆ T) : Advance P Q T x y :=
  ⟨h.sub,h.keep,h.only.trans (union_subset_union (Subset.refl _) hs),h.path,h.fixed⟩

theorem Advance.less (h : Advance P Q S x y) : groups Q ≤ groups P :=
  g.spread_anti (fun _ _ _ _ hw => g.lift_walk hw h.sub)
theorem Advance.pay_nn (h : Advance P Q S x y) : 0 ≤ joinsPaid P Q :=
  sub_nonneg.mpr (by exact_mod_cast h.less)

/-- If two previously separate pinned vertices meet, an actual anchor
class disappears even if the vertices are not themselves anchors. -/
theorem Advance.merged (h : Advance P Q S x y) (hv : Pinned g H P.material v)
    (hw : Pinned g H P.material w) (hne : ¬ g.walk P.material v w)
    (hc : g.walk Q.material v w) : 1 ≤ joinsPaid P Q := by
  obtain ⟨z,hz,h1⟩ := hv
  obtain ⟨l,hl,h2⟩ := hw
  have hn : ¬ g.walk P.material z l := fun hh =>
    hne (g.walk_trans h1 (g.walk_trans hh (g.walk_symm h2)))
  have hq := g.walk_trans (g.lift_walk (g.walk_symm h1) h.sub)
    (g.walk_trans hc (g.lift_walk h2 h.sub))
  have hlt : groups Q + 1 ≤ groups P := g.spread_strict h.sub hz hl hn hq
  unfold joinsPaid
  have h' : (groups Q:ℚ) + 1 ≤ groups P := by exact_mod_cast hlt
  linarith only [h']
omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem charge_add (u : I → ℚ) (P Q R : Prefix g a H) :
    charge u P Q + charge u Q R = charge u P R := by unfold charge;ring
omit [DecidableEq I] in
theorem joins_add (P Q R : Prefix g a H) :
    joinsPaid P Q + joinsPaid Q R = joinsPaid P R := by unfold joinsPaid;ring


omit [Fintype V] [DecidableEq V] in
theorem Advance.tag_eq (h : Advance P Q S x y) (he : Q.claims=P.claims) : Q.tag=P.tag := by
  funext i
  by_cases hi : i ∈ P.claims
  · exact h.fixed _ hi
  exact (Q.blank i (by rwa [he])).trans (P.blank i hi).symm

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Prefix.collected (P : Prefix g a H) (u : I → ℚ) :
    Cfg.phys*g.bill P.material - ∑ i ∈ P.claims,earned g a u P.material i ≤ debit u P :=
  sub_le_sub_left (P.rate u) _

def Link (g : Net V E D) (x y : V) (b : ℚ) : Prop :=
  ∃ F, g.walk F x y ∧ Cfg.phys * g.bill F ≤ b

def Visible (P : Prefix g a H) (x : V) (S : Finset I) : Prop :=
  ∃ i ∈ S, i ∈ P.claims ∧ g.walk P.material x (entry g a i (P.tag i))

instance visibleDec (P : Prefix g a H) (x : V) (B : Finset I) :
    Decidable (Visible P x B) := by unfold Visible;infer_instance

def bonus (P : Prefix g a H) (x : V) (S : Finset I) (b : ℚ) :=
  if Visible P x S then b else 0

omit [DecidableEq V] [Fintype V] in
theorem bonus_nn (P : Prefix g a H) (x : V) (S : Finset I) (hb : 0 ≤ b) :
    0 ≤ bonus P x S b := by unfold bonus; split <;> first | exact hb | exact le_rfl

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
theorem Link.symm (h : Link g x y b) : Link g y x b := by
  obtain ⟨F,hw,he⟩ := h
  exact ⟨F,g.walk_symm hw,he⟩

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
theorem Link.compose (h : Link g x y b) (hh : Link g y z c) : Link g x z (b+c) := by
  obtain ⟨F,hF,hb⟩ := h
  obtain ⟨G,hG,hc⟩ := hh
  refine ⟨F ∪ G,g.walk_trans (g.lift_walk hF subset_union_left)
    (g.lift_walk hG subset_union_right),?_⟩
  linarith only [hb,hc,mul_le_mul_of_nonneg_left (g.union_le F G) phys_pos.le]

omit [DecidableEq V] [Fintype V] in
theorem Advance.untouched (h : Advance P Q K x y) (hd : Disjoint K S) :
    ∀ i ∈ S, i ∈ Q.claims → i ∈ P.claims :=
  fun _ hi h' => (mem_union.mp (h.only h')).resolve_right (disjoint_right.mp hd hi)

theorem Advance.seen_after (h : Advance P Q K x y) (hx : Pinned g H P.material x)
    (hd : Disjoint K S) (h0 : ¬ Visible P x S) (hb : 0 ≤ b) :
    bonus Q y S b ≤ b * joinsPaid P Q := by
  unfold bonus
  split
  next hv =>
    obtain ⟨i,hi,hq,hc⟩ := hv
    have hp := h.untouched hd i hi hq
    have hne : ¬g.walk P.material x (entry g a i (P.tag i)) := fun hw => h0 ⟨i,hi,hp,hw⟩
    rw [h.fixed _ hp] at hc
    have hle := h.merged hx (P.hold _ hp) hne (g.walk_trans h.path hc)
    exact le_mul_of_one_le_right hb hle
  · exact mul_nonneg hb h.pay_nn


omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Visible.sub (h : Visible P x S) (hs : S ⊆ T) : Visible P x T := by
  obtain ⟨i,hi,hp,hw⟩ := h
  exact ⟨i,hs hi,hp,hw⟩

def Short (P : Prefix g a H) (x y : V) (c : ℚ) : Prop :=
  ∃ F, g.walk (P.material ∪ F) x y ∧ Cfg.phys*g.bill F ≤ c

omit [Fintype V] [DecidableEq V] in
theorem Advance.short (hp : Advance P Q S x y) (he : Q.claims=P.claims)
    (hc : charge u P Q ≤ c) : Short P x y c := by
  refine ⟨Q.material \ P.material,?_,?_⟩
  · rw [union_sdiff_of_subset hp.sub]; exact hp.path
  · unfold charge debit at hc
    rw [he,hp.tag_eq he] at hc
    linarith only [hc,congrArg (fun x => Cfg.phys*x) (g.bill_diff hp.sub)]

def potential (P : Prefix g a H) (A : Finset I) : ℕ :=
  groups P + (A \ P.claims).card

theorem Advance.amount (ha : Advance P Q S x y) (hs : S ⊆ A) :
    potential Q A + (Q.claims \ P.claims).card + (groups P - groups Q) = potential P A := by
  have hsub : Q.claims \ P.claims ⊆ A \ P.claims := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hs ((mem_union.mp (ha.only h1)).resolve_left h2),h2⟩
  have he : (A \ P.claims) \ (Q.claims \ P.claims) = A \ Q.claims := by
    ext i
    have h1 : i ∈ P.claims → i ∈ Q.claims := fun h => ha.keep h
    simp only [mem_sdiff]; tauto
  have hcard := card_sdiff_of_subset hsub
  rw [he] at hcard
  have := card_le_card hsub
  have := ha.less
  unfold potential
  omega

theorem Advance.mono (ha : Advance P Q S x y) (hs : S ⊆ A) :
    potential Q A ≤ potential P A := by have := ha.amount hs; omega

/-- A call passing the cheap test does not recurse. Every other call
that delivers its quoted amount has made measurable progress. -/
theorem Advance.strict (ha : Advance P Q S x y) (hs : S ⊆ A)
    (hno : ¬Short P x y (c+k))
    (hc : charge u P Q ≤ c + k*(1 + joinsPaid P Q)) :
    potential Q A < potential P A := by
  by_contra! hn
  have h1 := ha.amount hs
  have h2 := ha.less
  have he : groups P = groups Q := by omega
  have hz : (Q.claims \ P.claims).card = 0 := by omega
  have heq : Q.claims=P.claims := Subset.antisymm (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp hz)) ha.keep
  apply hno
  apply ha.short heq (u:=u)
  simpa [joinsPaid,he] using hc

def beginAt (g : Net V E D) (a : I → Menu D) (H : Finset V) : Prefix g a H :=
  ⟨∅,∅,fun _ => none,by simp,by simp,by simp,by simp⟩

omit [DecidableEq I] [DecidableEq V] [Fintype V] in
theorem starts (g : Net V E D) (a : I → Menu D) (hx : x ∈ H) :
    Pinned g H (beginAt g a H).material x :=
  ⟨x,hx,g.walk_self _ _⟩

omit [DecidableEq I] in
theorem one_start (P : Prefix g a {x}) : groups P = 1 := by simp [groups,Net.spread]

def Prefix.introduce (P : Prefix g a H) (x : V) : Prefix g a (insert x H) :=
  ⟨P.material,P.claims,P.tag,P.blank,P.valid,P.serve,fun i hi => by
    obtain ⟨v,hv,hw⟩ := P.hold i hi
    exact ⟨v,mem_insert_of_mem hv,hw⟩⟩

omit [DecidableEq I] in
theorem Prefix.one_more (P : Prefix g a H) (x : V) :
    (groups (P.introduce x):ℚ) ≤ (groups P:ℚ)+1 := by
  have h1 : groups (P.introduce x) ≤ groups P+1 := by
    simp only [groups,Net.spread,introduce,image_insert]
    exact card_insert_le _ _
  exact_mod_cast h1

variable [Fintype E]
open R67.Net.Band
def direct (g : Net V E D) (x y : V) : ℚ :=
  Cfg.phys * routeCost g univ (baseCost g univ) x y

omit [DecidableEq I] in
theorem direct_link (hw : g.walk univ x y) : Link g x y (direct g x y) := by
  have hr := trip_base ((route_spec base_nn).real _ _ hw)
  obtain ⟨F,_,hc,he⟩ := hr
  exact ⟨F,he _ (mem_singleton_self _),mul_le_mul_of_nonneg_left hc phys_pos.le⟩

theorem direct_le (hw : Link g x y c) : direct g x y ≤ c := by
  obtain ⟨F,hf,hc⟩ := hw
  obtain ⟨a,ha,h⟩ := Net.to_root (g:=g) (x:=x) (S:={y}) (subset_univ F)
    (fun _ hv => by rw [mem_singleton.mp hv]; exact hf)
  obtain ⟨w,hw,hq⟩ := base_code h (mem_singleton_self _)
  exact (mul_le_mul_of_nonneg_left ((shortest (route_spec base_nn) hq).trans
    (hw.trans ha)) phys_pos.le).trans hc

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Link.nn (hc : Link g x y c) : 0 ≤ c := by
  obtain ⟨F,_,he⟩ := hc
  exact (mul_nonneg phys_pos.le (g.bill_nn F)).trans he

structure Desk (g : Net V E D) (a : I → Menu D) (u : I → ℚ) (L : Finset I) (h : ℚ)
    (q : V → V → ℚ) : Prop where
  fee : 0 ≤ h
  nonneg : ∀ x y, g.walk univ x y → 0 ≤ q x y


omit [DecidableEq I] in
theorem ground (g : Net V E D) (a : I → Menu D) (u : I → ℚ) :
    Desk g a u ∅ 0 (direct g) :=
  ⟨le_rfl,fun _ _ hw => (direct_link hw).nn⟩

def jointPrice (g : Net V E D) (q : V → V → ℚ) (h : ℚ) (x y : V) :=
  min (direct g x y) (q x y + h)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Link.weaken (h : Link g x y b) (he : b ≤ c) : Link g x y c := by
  obtain ⟨F,h1,h2⟩ := h
  exact ⟨F,h1,h2.trans he⟩

omit [Fintype V] [DecidableEq V] in
theorem Link.reachable (h : Link g x y c) : g.walk univ x y := by
  obtain ⟨F,hf,_⟩ := h
  exact g.lift_walk hf (subset_univ _)


omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem valued {C : ℚ} (he : g.within x y C) : Link g x y (Cfg.phys*C) := by
  obtain ⟨Q,hq,hc⟩ := he
  exact ⟨Q,hq,mul_le_mul_of_nonneg_left hc phys_pos.le⟩

end
end R65.Supply.Sale
