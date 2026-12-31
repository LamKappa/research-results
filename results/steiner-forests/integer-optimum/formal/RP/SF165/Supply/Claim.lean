import RP.SF165.Supply.Board

/-! Replaying the chosen local plan. Each first acquisition stores its own
certificate for subsequent jumps. The shortfall for this ID is paid once. -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}
open Net.Band
variable {l : List (V × V)}



def load (P : Prefix g a H) (B : Finset I) (X : Finset V) :=
  B.filter fun i => connects g P.material ((a i).packet (selected g a X i)) ∧
    Pinned g H P.material (entry g a i (selected g a X i))

def stamp (P : Prefix g a H) (B : Finset I) (X : Finset V) (i : I) :=
  if i ∈ P.claims then P.tag i else if i ∈ load P B X then selected g a X i else none

def claim (P : Prefix g a H) (B : Finset I) (X : Finset V) : Prefix g a H where
  material := P.material
  claims := P.claims ∪ load P B X
  tag := stamp P B X
  blank := by
    intro i hi
    have h₁ : i ∉ P.claims := fun h => hi (mem_union_left _ h)
    have h₂ : i ∉ load P B X := fun h => hi (mem_union_right _ h)
    rw [stamp,ite_eq_right h₁,ite_eq_right h₂]
  valid := by
    intro i hi
    unfold stamp
    split
    next h => exact P.valid _ h
    next h =>
      rw [ite_eq_left ((mem_union.mp hi).resolve_left h)]
      exact (a i).member _
  serve := by
    intro i hi
    unfold stamp
    split
    next h => exact P.serve _ h
    next h =>
      have hh := (mem_union.mp hi).resolve_left h
      rw [ite_eq_left hh]
      exact (mem_filter.mp hh).2.1
  hold := by
    intro i hi
    unfold stamp
    split
    next h => exact P.hold _ h
    next h =>
      have hh := (mem_union.mp hi).resolve_left h
      rw [ite_eq_left hh]
      exact (mem_filter.mp hh).2.2

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem stamp_fixed (hi : i ∈ P.claims) : (claim P B X).tag i = P.tag i :=
  ite_eq_left hi

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem claim_ok (hx : Pinned g H P.material x) (hw : witnessed g a B X)
    (hr : ∀ v ∈ X, g.walk P.material x v)
    (hd : Disjoint B P.claims) (u : I → ℚ) :
    (claim P B X).claims=P.claims ∪ B ∧
      charge u P (claim P B X) = adjustment g a B X - ∑ i ∈ B, u i := by
  have he : load P B X = B := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro i hi
    have h1 (j) := hr _ (hw i hi j).1
    have h2 (j) := hr _ (hw i hi j).2
    exact mem_filter.mpr ⟨hi,fun j => g.walk_trans (g.walk_symm (h1 j)) (h2 j),
      hx.push (h1 center) (Subset.refl _)⟩
  have hh : (claim P B X).claims = P.claims ∪ B := by simp only [claim,he]
  refine ⟨hh,?_⟩
  have h₁ : (∑ i ∈ P.claims, actual a u (claim P B X).tag i) =
      ∑ i ∈ P.claims, actual a u P.tag i := by
    apply sum_congr rfl
    intro i hi
    rw [actual,actual,stamp_fixed hi]
  have h₂ : (∑ i ∈ B, actual a u (claim P B X).tag i) =
      (∑ i ∈ B,u i) - adjustment g a B X := by
    unfold adjustment
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hne := disjoint_left.mp hd hi
    simp only [actual,claim,stamp,ite_eq_right hne,he,ite_eq_left hi]
  rw [charge,debit,debit,hh,sum_union hd.symm,h₁,h₂]
  change Cfg.phys*g.bill P.material - _ - _ = _
  ring

def panel (rt : Router g a) : List (V × V) → Action g a
  | [] => fun _ P => ⟨P,0⟩
  | (x,y)::l => fun H P =>
      let e := rt x y H P
      let d := panel rt l H e.out
      ⟨d.out,e.ticks+d.ticks⟩

theorem panel_ok (hd : Delivers g a L u h q κ rt)
    (hs : ((Y,c),l) ∈ Net.Band.Desk.scripts g univ (jointPrice g q h) n X)
    (hx : Pinned g H P.material x) (hr : ∀ v ∈ X, g.walk P.material x v) :
    let d := panel (joint q h rt) l H P
    X ⊆ Y ∧ Advance P d.out L x x ∧ (∀ v ∈ Y, g.walk d.out.material x v) ∧
    charge u P d.out ≤ c+h*joinsPaid P d.out ∧ Bound P d L κ n := by
  induction n generalizing X P l c with
  | zero =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [Net.Band.Desk.scripts] using hs
    have ha := Advance.nil P x L
    exact ⟨Subset.refl _,ha,hr,by simp [panel,charge,joinsPaid],Bound.simple ha le_rfl _⟩
  | succ n ih =>
    rw [Net.Band.Desk.scripts,mem_insert,mem_biUnion] at hs
    rcases hs with h'|⟨⟨v,w⟩,_,h'⟩
    · obtain ⟨he,rfl⟩ := Prod.mk.inj h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have ha := Advance.nil P x L
      exact ⟨Subset.refl _,ha,hr,by simp [panel,charge,joinsPaid],
        Bound.simple ha (Nat.zero_le _) _⟩
    split at h'
    next he =>
      obtain ⟨⟨⟨T,r⟩,l'⟩,hj,hj'⟩ := mem_image.mp h'
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [Net.Band.Desk.prefixArc] using hj'
      let Q := (joint q h rt v w H P).out
      have h1 := hr v he.1
      obtain ⟨h2,h3,h4⟩ := joint_ok hd ((Net.Band.Desk.can_test g univ v w).mp he.2)
        (hx.push h1 (Subset.refl _))
      have h5 : Advance P Q L x x := ⟨h2.sub,h2.keep,h2.only,g.walk_self _ _,h2.fixed⟩
      have h6 : ∀ z ∈ insert w X, g.walk Q.material x z := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hh
        · exact g.walk_trans (g.lift_walk h1 h2.sub) h2.path
        exact g.lift_walk (hr _ hh) h2.sub
      obtain ⟨h7,h8,h9,h10,h11⟩ := ih hj (h5.pin hx) h6
      refine ⟨(subset_insert _ _).trans h7,h5.next h8,h9,?_,?_⟩
      · rw [← charge_add _ _ Q _,← joins_add _ Q _]
        change charge _ _ Q ≤ _ + h*joinsPaid _ Q at h3
        dsimp only [panel]
        linarith only [h3,h10]
      · rw [Nat.add_comm n 1]
        exact h4.next h11
    next => simp at h'

end
end R65.Supply.Sale.Dispatch

/- CostItem -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}
open Net.Band
variable {l : List (V × V)}


def approved (g : Net V E D) (a : I → Menu D) (q : V → V → ℚ) (h b : ℚ)
    (n : ℕ) (x y : V) (B : Finset I) (c : ℚ) :=
  (Net.Band.Desk.scripts g univ (jointPrice g q h) n {x}).filter fun l =>
    l.1.2 + adjustment g a B l.1.1=c ∧ admissible g a b x y B l.1.1

def pointer (g : Net V E D) (a : I → Menu D) (q : V → V → ℚ) (h b : ℚ)
    (n : ℕ) (x y : V) (B : Finset I) (c : ℚ) :=
  (approved g a q h b n x y B c).serial.head?.getD ((∅,0),[])


theorem witness (hc : (x,y,B,c) ∈ pieces g a S q h b r n) :
    let l := pointer g a q h b n x y B c
    l ∈ Net.Band.Desk.scripts g univ (jointPrice g q h) n {x} ∧
      l.1.2 + adjustment g a B l.1.1 = c ∧ y ∈ l.1.1 ∧ witnessed g a B l.1.1 := by
  obtain ⟨_,_,X,w,hX,ha,he⟩ := in_pieces.mp hc
  obtain ⟨j,hj⟩ := Net.Band.Desk.backptr hX
  have hm : ((X,w),j) ∈ approved g a q h b n x y B c :=
    mem_filter.mpr ⟨hj,he.symm,ha⟩
  unfold pointer
  cases hh : (approved g a q h b n x y B c).serial.head? with
  | none =>
    have hs := mem_serial.mpr hm
    rw [List.head?_eq_none_iff.mp hh] at hs
    contradiction
  | some e =>
    have hv : e ∈ approved g a q h b n x y B c :=
      mem_serial.mp (List.mem_of_mem_head? (by simp [hh]))
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hv
    exact ⟨h1,h2,h3.1,h3.2.1⟩

def fulfill (q : V → V → ℚ) (h b : ℚ) (n : ℕ) (rt : Router g a)
    (x y : V) (B : Finset I) (c : ℚ) : Action g a :=
  fun H P =>
    let l := pointer g a q h b n x y B c
    let e := panel (joint q h rt) l.2 H P
    ⟨claim e.out B l.1.1,e.ticks⟩

theorem fulfill_ok (hd : Delivers g a L u h q κ rt)
    (hc : (x,y,B,c) ∈ pieces g a S q h b r n) (hl : Disjoint L B)
    (hx : Pinned g H P.material x) (hs : Disjoint B P.claims) :
    let e := fulfill q h b n rt x y B c H P
    Advance P e.out (L ∪ B) x y ∧ B ⊆ e.out.claims ∧
      charge u P e.out ≤ c - (∑ i ∈ B, u i) + h*joinsPaid P e.out ∧
      Bound P e (L ∪ B) κ n := by
  let l := pointer g a q h b n x y B c
  let e := panel (joint q h rt) l.2 H P
  let R := claim e.out B l.1.1
  obtain ⟨hh,hfee,hy,hw⟩ := witness hc
  change l.1.2 + adjustment g a B l.1.1 = c at hfee
  have h0 : ∀ v ∈ ({x} : Finset V), g.walk P.material x v := by
    intro v hv
    rw [mem_singleton.mp hv];exact g.walk_self _ _
  obtain ⟨_,hr,hv,hpay,hb⟩ := panel_ok (Y:=l.1.1) (c:=l.1.2) (l:=l.2) hd hh hx h0
  have he : Advance P e.out L x x := hr
  have h1 : Disjoint B e.out.claims := disjoint_left.mpr (fun i hi he' =>
    disjoint_left.mp hs hi (he.untouched hl i hi he'))
  obtain ⟨h2,h3⟩ := claim_ok (he.pin hx) hw hv h1 u
  change Advance P R (L ∪ B) x y ∧ B ⊆ R.claims ∧ charge u P R ≤
    c - (∑ i ∈ B, u i) + h*joinsPaid P R ∧ Bound P ⟨R,e.ticks⟩ (L ∪ B) κ n
  change R.claims=e.out.claims ∪ B at h2
  have h4 : Advance e.out R (L ∪ B) x y :=
    ⟨Subset.refl _,by rw [h2];exact subset_union_left,by
      rw [h2];exact union_subset_union (Subset.refl _) subset_union_right,hv _ hy,fun _ hi => stamp_fixed hi⟩
  refine ⟨(he.allow subset_union_left).next h4,by rw [h2];exact subset_union_right,?_,?_⟩
  · rw [← charge_add _ _ e.out _]
    change charge u P e.out + charge u e.out (claim e.out B l.1.1) ≤
      c - _ + h*joinsPaid P e.out
    rw [h3]
    linarith only [hpay,hfee]
  intro A hA
  have h5 := hb A (subset_union_left.trans hA)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h4.mono hA)) e.ticks).trans h5

end
end R65.Supply.Sale.Dispatch

/- CostBook -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


def Works (g : Net V E D) (a : I → Menu D) (L : Finset I) (u : I → ℚ) (h : ℚ)
    (d : Device V I Γ) (κ n : ℕ) (step : Γ → Action g a) :=
  ∀ j H (P : Prefix g a H), Pinned g H P.material (d.src j) →
    Disjoint (d.info j).keys P.claims →
    let e := step j H P
    Advance P e.out (L ∪ (d.info j).keys) (d.src j) (d.dst j) ∧
      charge u P e.out ≤ (d.info j).price + h*joinsPaid P e.out ∧
      Bound P e (L ∪ (d.info j).keys) κ n

def assigned {R : Finset (Spec V I)} (q : V → V → ℚ) (h b : ℚ) (n : ℕ)
    (rt : Router g a) (j : ↥R) : Action g a :=
  fulfill q h b n rt j.val.1 j.val.2.1 j.val.2.2.1 j.val.2.2.2

theorem works_ok {rt : Router g a} (hd : Delivers g a L u h q κ rt)
    (hs : Disjoint L S) (ht : ∀ i ∈ S, 0 ≤ tax i) (b : ℚ) (r n : ℕ) :
    Works g a L u h (device (pieces g a S q h b r n) u tax) κ n
      (assigned q h b n rt) := by
  rintro ⟨⟨x,y,B,c⟩,hj⟩ H P hx hB
  have h1 : B ⊆ S := (in_pieces.mp hj).1
  obtain ⟨ha,_,hb,hc⟩ := fulfill_ok hd hj (hs.mono_right h1) hx hB
  have h2 : 0 ≤ ∑ i ∈ B, tax i := sum_nonneg fun _ hi => ht _ (h1 hi)
  exact ⟨ha,hb.trans (add_le_add (le_add_of_nonneg_right h2) le_rfl),hc⟩

def via (P : Prefix g a H) (x v z : V) := pay (pay P x v) v z

omit [QCode V] in
theorem paid_link (hl : Link g v y b) (hw : g.walk P.material x v)
    (u : I → ℚ) :
    Advance P (via P x v y) ∅ x y ∧ charge u P (via P x v y) ≤ b := by
  have h1 : g.walk (P.material ∪ ∅) x v := g.lift_walk hw subset_union_left
  obtain ⟨h2,h3⟩ := on_route (P:=P) h1 ∅
  obtain ⟨h4,h5⟩ := link_price hl (pay P x v) ∅
  refine ⟨h2.next h4,?_⟩
  have h6 := (checkout P x v u).trans h3
  have h7 := (checkout (pay P x v) v y u).trans h5
  rw [g.bill_empty,mul_zero] at h6
  rw [via,← charge_add _ _ (pay P x v) _]
  exact (add_le_add h6 h7).trans_eq (zero_add _)

omit [QCode V] in
theorem via_links (hx : Link g x v b) (hy : Link g v y b)
    (P : Prefix g a H) (u : I → ℚ) :
    Advance P (via P x v y) ∅ x y ∧ g.walk (via P x v y).material x v ∧
      charge u P (via P x v y) ≤ b+b := by
  obtain ⟨h2,h3⟩ := link_price hx P ∅
  obtain ⟨h4,h5⟩ := link_price hy (pay P x v) ∅
  refine ⟨h2.next h4,g.lift_walk h2.path h4.sub,?_⟩
  rw [via,← charge_add _ _ (pay P x v) _]
  exact add_le_add ((checkout P x v u).trans h3) ((checkout (pay P x v) v y u).trans h5)
end
end R65.Supply.Sale.Dispatch
