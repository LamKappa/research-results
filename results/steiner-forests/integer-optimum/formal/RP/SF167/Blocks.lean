import RP.SF167.Finish
/-! Quotient blocks of a physical prefix. Activations distinguish any split
name, including those with one endpoint on a previously quiet branch. -/
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
variable {P B H : Finset E} {x y z' : V}

theorem walk_self (P : Finset E) (x : V) : g.walk P x x := .refl
theorem walk_symm (h : g.walk P x y) : g.walk P y x :=
  g.walk_iff_cut.mpr fun _ h' => (g.walk_const h h').symm

theorem walk_trans (h : g.walk P x y) (k : g.walk P y z') : g.walk P x z' :=
  g.walk_iff_cut.mpr fun _ h' => (g.walk_const h h').trans (g.walk_const k h')

theorem walk_edge {e : E} (h : e ∈ P) :
    g.walk P (g.ends e).1 (g.ends e).2 :=
  .snoc .refl ⟨e,by simp [paid,h],Or.inl rfl⟩

structure Minimal (P H : Finset E) : Prop where
  serves : g.completes P H
  necessary : ∀ e ∈ H, ¬ g.completes P (H.erase e)

theorem minimal_empty (h : g.serves P) : g.Minimal P ∅ :=
  ⟨by simpa [completes] using h, by simp⟩

theorem min_cut (h : g.Minimal P H) {e : E} (he : e ∈ H) :
    ∃ l, g.closed P l ∧ g.closed (H.erase e) l ∧ g.jump l e = 1 ∧ g.sig l ≠ 0 := by
  have hn := h.necessary e he
  rw [completes,serves_iff] at hn
  push Not at hn
  obtain ⟨l,hl,hneq⟩ := hn
  obtain ⟨hp,hf⟩ := g.closed_union.mp hl
  refine ⟨l,hp,hf,?_,hneq⟩
  apply (bit_cases _).resolve_left
  intro hj
  apply hneq
  apply g.serves_iff.mp h.serves
  refine g.closed_union.mpr ⟨hp,?_⟩
  intro i hi
  rcases eq_or_ne i e with rfl|hne
  · exact sub_eq_zero.mp hj
  · exact hf _ (mem_erase.mpr ⟨hne,hi⟩)

theorem min_used (h : g.Minimal P H) {s : E → D → Bit} (hs : g.Routing P H s)
    {e : E} (he : e ∈ H) : s e ≠ 0 := by
  obtain ⟨l,hp,hf,hj,hneq⟩ := g.min_cut h he
  have eq := g.unique_row hs he hp (show g.jump l e ≠ 0 by rw [hj]; exact one_ne_zero)
    (fun i hi hn => sub_eq_zero.mpr (hf _ (mem_erase.mpr ⟨hn,hi⟩)))
  rwa [← eq]

theorem residual_minimal (hf : g.completes P H) :
    ∃ R ⊆ H, g.Minimal P R := by
  let S := H.powerset.filter (g.completes P)
  have hn : S.Nonempty := ⟨H, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H),hf⟩⟩
  obtain ⟨R,hR,hl⟩ := S.exists_min_image card hn
  have hh := mem_filter.mp hR
  have sub := mem_powerset.mp hh.1
  refine ⟨R,sub,hh.2,?_⟩
  intro e he hdel
  have hm : R.erase e ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e R).trans sub),hdel⟩
  exact (not_lt_of_ge (hl _ hm)) (card_lt_card (erase_ssubset he))

variable [Fintype V] [DecidableEq V]

def block (P : Finset E) (x : V) : Finset V := univ.filter fun v => g.walk P v x
def parts (P : Finset E) := univ.image (g.block P)
def tag (S : Finset V) : V → Bit := fun v => if v ∈ S then 1 else 0

omit [DecidableEq V] in
theorem in_block : x ∈ g.block P y ↔ g.walk P x y := by simp [block]
omit [DecidableEq V] in
theorem block_self (P : Finset E) (x : V) : x ∈ g.block P x := g.in_block.mpr (g.walk_self P x)
theorem mem_parts (P : Finset E) (x : V) : g.block P x ∈ g.parts P :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

omit [DecidableEq V] in
theorem block_eq : g.block P x = g.block P y ↔ g.walk P x y := by
  constructor
  · intro he
    exact g.in_block.mp (he ▸ g.block_self P x)
  · intro h
    ext v
    rw [in_block,in_block]
    exact ⟨fun h' => g.walk_trans h' h,fun h' => g.walk_trans h' (g.walk_symm h)⟩

theorem eq_of_in_part {S : Finset V} (hS : S ∈ g.parts P) (x : V) :
    x ∈ S ↔ S = g.block P x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hS
  rw [in_block,eq_comm,block_eq]

theorem const_part {S : Finset V} (hS : S ∈ g.parts P) :
    g.closed P (tag S) := by
  intro i hi
  simp only [tag,g.eq_of_in_part hS,g.block_eq.mpr (g.walk_edge hi)]

instance (priority := high) decActive (S : Finset V) :
    Decidable (g.sig (tag S) ≠ 0) := by
  letI := g.data.names
  exact instDecidableNot

def active (P : Finset E) := (g.parts P).filter fun S => g.sig (tag S) ≠ 0
theorem active_closed {S : Finset V} (hS : S ∈ g.active P) :
    g.closed P (tag S) := g.const_part (mem_filter.mp hS).1
theorem active_need {S : Finset V} (hS : S ∈ g.active P) : g.sig (tag S) ≠ 0 :=
  (mem_filter.mp hS).2

theorem idle_iff : g.active P = ∅ ↔ g.serves P := by
  constructor
  · intro he d
    by_contra hn
    let S := g.block P (g.ask d).2
    have h1 : (g.ask d).1 ∉ S := fun h => hn (g.in_block.mp h)
    have h2 : (g.ask d).2 ∈ S := g.block_self _ _
    have ha : S ∈ g.active P := by
      refine mem_filter.mpr ⟨g.mem_parts _ _,?_⟩
      intro h0
      have hj := congrFun h0 d
      simp [sig,tag,h1,h2] at hj
    simp [he] at ha
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    exact g.active_need hs (g.serves_iff.mp h _ (g.active_closed hs))

def cap (l : V → Bit) (e : E) : ℚ := if g.jump l e = 0 then 0 else 1
def load (P : Finset E) (e : E) : ℚ := ∑ S ∈ g.active P, g.cap (tag S) e
omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem cap_nn (l : V → Bit) (e : E) : 0 ≤ g.cap l e := by unfold cap; split <;> norm_num

theorem load_nn (P : Finset E) (e : E) : 0 ≤ g.load P e :=
  sum_nonneg fun _ _ => g.cap_nn _ _
theorem load_paid {e : E} (he : e ∈ P) : g.load P e = 0 := by
  apply sum_eq_zero
  intro S hS
  simp [cap,jump,g.active_closed hS e he]


def hit (P H : Finset E) : Finset (Finset V) :=
  H.image (fun e => g.block P (g.ends e).1) ∪ H.image (fun e => g.block P (g.ends e).2)

theorem hitL {e : E} (he : e ∈ H) (P : Finset E) :
    g.block P (g.ends e).1 ∈ g.hit P H :=
  mem_union_left _ (mem_image.mpr ⟨e,he,rfl⟩)
theorem hitR {e : E} (he : e ∈ H) (P : Finset E) :
    g.block P (g.ends e).2 ∈ g.hit P H :=
  mem_union_right _ (mem_image.mpr ⟨e,he,rfl⟩)
theorem hit_part : g.hit P H ⊆ g.parts P := by
  intro B hB
  rcases mem_union.mp hB with h|h
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact g.mem_parts P _
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact g.mem_parts P _

omit [DecidableEq V] in
/-- A minimal completion cannot have a redundant loop on the quotient. -/
theorem min_noloop (h : g.Minimal P H) {e : E} (he : e ∈ H) :
    g.block P (g.ends e).1 ≠ g.block P (g.ends e).2 := by
  obtain ⟨l,hp,_,hj,_⟩ := g.min_cut h he
  intro eq
  have eq' := g.walk_const (g.block_eq.mp eq) hp
  simp [jump,eq'] at hj

theorem edge_hit (h : g.Minimal P H) {e : E} (he : e ∈ H) {S : Finset V}
    (hs : S ∈ g.parts P) :
    g.cap (tag S) e =
    (if S=g.block P (g.ends e).1 then 1 else 0)+(if S=g.block P (g.ends e).2 then 1 else 0) := by
  simp only [cap, jump,tag,g.eq_of_in_part hs]
  have hd := g.min_noloop h he
  by_cases h1 : S=g.block P (g.ends e).1
  · rw [h1]
    simp [hd]
  by_cases h2 : S=g.block P (g.ends e).2
  · simp [h2,Ne.symm hd]
  · simp [h1,h2]

/-- Every prescribed assignment of binary differences on the remaining
edges is induced by a coloring of the blocks they touch. -/
theorem hit_bound (h : g.Minimal P H) : H.card ≤ (g.hit P H).card := by
  let left : (e : ↥H) → ↥(g.hit P H) := fun e => ⟨_,g.hitL e.property P⟩
  let right : (e : ↥H) → ↥(g.hit P H) := fun e => ⟨_,g.hitR e.property P⟩
  let grad : (↥(g.hit P H) → Bit) → (↥H → Bit) :=
    fun c e => c (left e) - c (right e)
  have hall : ∀ e : ↥H, ∃ l, g.closed P l ∧ g.closed (H.erase e.val) l ∧ g.jump l e.val = 1 := by
    intro e
    obtain ⟨l,hp,hf,hj,_⟩ := g.min_cut h e.property
    exact ⟨l,hp,hf,hj⟩
  choose l hl using hall
  have hex : ∀ B : ↥(g.hit P H), ∃ v, g.block P v = B.val := by
    intro B
    obtain ⟨v,_,hv⟩ := mem_image.mp (g.hit_part B.property)
    exact ⟨v,hv⟩
  choose root hr using hex
  have surj : Function.Surjective grad := by
    intro y
    refine ⟨fun B => ∑ e : ↥H, y e * l e (root B),?_⟩
    funext i
    unfold grad
    rw [← sum_sub_distrib,sum_eq_single i]
    · have h1 := g.walk_const (g.block_eq.mp (hr (left i))) (hl i).1
      have h2 := g.walk_const (g.block_eq.mp (hr (right i))) (hl i).1
      dsimp only [left,right] at h1 h2 ⊢
      rw [← mul_sub,h1,h2]
      change y i * g.jump (l i) i.val = _
      rw [(hl i).2.2,mul_one]
    · intro j _ hne
      have h1 := g.walk_const (g.block_eq.mp (hr (left i))) (hl j).1
      have h2 := g.walk_const (g.block_eq.mp (hr (right i))) (hl j).1
      have h3 := (hl j).2.1 i.val
        (mem_erase.mpr ⟨fun eq => hne (Subtype.ext eq.symm),i.property⟩)
      dsimp only [left,right] at h1 h2 ⊢
      rw [h1,h2,h3,sub_self]
    · simp
  have card := Fintype.card_le_of_surjective grad surj
  simp only [Fintype.card_fun,Fintype.card_coe] at card
  exact (Nat.pow_le_pow_iff_right (show 1 < Fintype.card Bit by decide)).mp card

end
end R67.Net
