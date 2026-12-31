import RP.SF165.Supply.Graph

/-! Returning to the original cut space. The terminal net need not keep
a virtual auxiliary edge, even when an accepted route used it. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D]
    [DecidableEq D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F : Finset E}
    {R H : Finset D} {Y : Finset (V × V)} {d : D} {l : V → Bit}
    {T : Finset (Material E D)} {B S Z : Finset (Mask D)} {i : Mask D}
    {h : History E} {s w : Mask D → ℚ} {τ : ℚ} {b : ListOf D}
    {full : Bool} {m : Mask D → Option D}

omit [DecidableEq D] [QCode D] [Fintype D] in
theorem silent_rows (h₀ : ∀ i ∈ Z,silentOn H i) (hz : i ∈ rows id Z) :
    silentOn H i := by
  obtain ⟨f,hf⟩ := mem_rows_iff.mp hz
  rw [←hf]
  intro d hd
  rw [sum_apply]
  exact sum_eq_zero fun j hj => by simp [h₀ _ hj _ hd]

omit [QCode V] [QCode D] [QCode E] in
theorem plain_read (hs : S ⊆ pool b R H) (hb : Law g P h b)
    (ha : Reads g R Y B) (hy : Together Y l)
    (hw : ∀ i ∈ S,∀ j,g.sig l (b.packet i j)=0)
    (hz : g.sig l ∈ rows id (B ∪ S)) : g.sig l=0 := by
  rw [rows_union] at hz
  obtain ⟨z,hz,u,hu,he⟩ := Submodule.mem_sup.mp hz
  have hv := silent_rows (Z:=S) (H:=R) (fun _ hi => (quiet (hs hi)).2.1) hu
  have h0 : z=0 := ha z hz l hy fun d hd => by
    rw [←he,Pi.add_apply,hv _ hd,add_zero]
  rw [h0,zero_add] at he
  have hq := hb.all S fun _ hi => (quiet (hs hi)).1
  rw [Parcel.plain_set] at hq
  apply hq _ (he ▸ hu)
  intro d hd
  obtain ⟨i,hi,j,rfl⟩ := Pouch.enters.mp hd
  exact hw _ hi j

theorem verified (hb : Law g P h b) (hs : S ⊆ pool b R H) (ha : Reads g R Y B)
    (hc : ∀ i ∈ B,silentOn H i)
    (hY : (graph g P H).onNames (jobs D Y) T)
    (hp : Provisional g P h s τ (B ∪ S) w m)
    (hd : ∀ i ∈ B,m i=none)
    (ht : ∀ i ∈ S,Sale.connects (graph g P H) T
      (liftPacket V ((table g P h s τ b full i).packet (m i)))) :
    Lift.detects g P (ship P T) (rows id (keep (B ∪ S) w m)) := by
  intro l hl hq hz
  have h0 (i) (hi : i ∈ keep (B ∪ S) w m) : silentOn H i := by
    rcases mem_union.mp (keep_sub hi) with h|h
    · exact hc _ h
    exact (quiet (hs h)).2.2
  have hclosed := recovered hl hq (silent_rows h0 hz)
  have hx : g.sig l ∈ rows id (plainRows (B ∪ S) w m) := by
    apply hp.plain_vector hz
    intro i hi
    rcases mem_union.mp (keep_sub hi) with hm|hm
    · rw [hd _ hm]; trivial
    have hv := realizedName hclosed (ht _ hm) center
    cases he : m i with
    | none => trivial
    | some d => rw [he] at hv; exact hv
  let S₀ := S.filter fun i => m i=none
  have hsub : plainRows (B ∪ S) w m ⊆ B ∪ S₀ := by
    intro i hi
    obtain ⟨hu,he⟩ := mem_filter.mp hi
    rcases mem_union.mp (keep_sub hu) with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨h,he⟩)
  apply plain_read ((filter_subset _ _).trans hs : S₀ ⊆ pool b R H) hb ha
    (together hclosed hY) _ (rows_mono id hsub hx)
  intro i hi j
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hv := realizedName hclosed (ht _ hi) j
  rw [he] at hv
  exact hv

def shelf (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (full : Bool) (i : Mask D) := liftMenu V (table g P h s τ b full i)

def mode (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (full : Bool) (H : Finset D)
    (T : Finset (Material E D)) (S : Finset (Mask D)) (i : Mask D) :=
  if i ∈ S then decode (Sale.realized (graph g P H) (shelf g P h s τ b full) T i)
  else none

def reward (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (full : Bool) (H : Finset D)
    (T : Finset (Material E D)) (S : Finset (Mask D)) (i : Mask D) :=
  if i ∈ S then Sale.earned (graph g P H) (shelf g P h s τ b full)
      (optional g P h s τ) T i
  else awards g P h s τ i

def submit (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (full : Bool) (H : Finset D)
    (T : Finset (Material E D)) (B S : Finset (Mask D)) :=
  order g P (ship P T) (B ∪ S) (reward g P h s τ b full H T S) (mode g P h s τ b full H T S)

theorem decoded (hi : i ∈ S) :
    let a := table g P h s τ b full
    let j := mode g P h s τ b full H T S i
    j ∈ (a i).choices ∧
    (shelf g P h s τ b full i).packet
      (Sale.realized (graph g P H) (shelf g P h s τ b full) T i)
        = liftPacket V ((a i).packet j) ∧
    reward g P h s τ b full H T S i =
        optional g P h s τ i - (a i).fee j := by
  intro a j
  simp only [j,mode,ite_eq_left hi]
  have h₁ := project (a:=a i) ((liftMenu V (a i)).member
    (Sale.connects (graph g P H) T))
  exact ⟨h₁.1,h₁.2.1,by
    rw [reward,ite_eq_left hi]
    exact congrArg (fun c => optional g P h s τ i-c) h₁.2.2⟩

theorem success (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ)
    (hb : Law g P h b) (hS : S ⊆ pool b R H) (ha : Reads g R Y B)
    (hB : B ⊆ g.labels P h) (hc : ∀ i ∈ B,silentOn H i)
    (hY : (graph g P H).onNames (jobs D Y) T)
    (he : ∀ i ∈ S,Sale.Known (graph g P H) (shelf g P h s τ b full) T i)
    (hx : Cfg.phys*(graph g P H).bill T <
      (∑ i ∈ B,awards g P h s τ i) +
        ∑ i ∈ S,Sale.earned (graph g P H) (shelf g P h s τ b full)
            (optional g P h s τ) T i) :
    Successful g P h Cfg.phys (awards g P h s τ) (submit g P h s τ b full H T B S) := by
  let u := reward g P h s τ b full H T S
  let n := mode g P h s τ b full H T S
  have hd := (separate hh ha hB b H).mono_right hS
  have sub : B ∪ S ⊆ g.labels P h :=
    union_subset hB fun _ hi => hb.listed (quiet (hS hi)).1
  have hp : Provisional g P h s τ (B ∪ S) u n := by
    refine ⟨sub,?_,?_⟩
    · intro i _
      by_cases hi : i ∈ S
      · simpa only [u,(decoded (g:=g) (P:=P) (h:=h) (s:=s) (τ:=τ) (H:=H)
          (T:=T) (b:=b) (full:=full) hi).2.2] using
          (sub_le_self (optional g P h s τ i) ((table g P h s τ b full i).fee_nonneg (n i))).trans
            (optional_le g P h s τ i)
      exact (ite_eq_right hi).le
    intro i hi d hmode
    have hsi : i ∈ S := by
      by_contra hn
      simp [n,mode,hn] at hmode
    obtain ⟨hv,_,hw⟩ := decoded (g:=g) (P:=P) (h:=h) (s:=s) (τ:=τ) (H:=H)
      (T:=T) (b:=b) (full:=full) hsi
    unfold n at hmode
    rw [hmode] at hv hw
    obtain ⟨_,hflex,hbit⟩ := table_mode.mp hv
    exact ⟨hbit,hflex,(hw.trans (alt_pay hh hs (sub hi) hflex)).le⟩
  apply settle hh hs ht hp
  · rw [price] at hx
    rw [sum_union hd]
    apply hx.trans_le
    apply add_le_add (le_of_eq (sum_congr rfl ?_)) (le_of_eq (sum_congr rfl ?_))
    · intro i hi
      exact (ite_eq_right (disjoint_left.mp hd hi)).symm
    intro i hi
    exact (ite_eq_left hi).symm
  apply verified hb hS ha hc hY hp
  · intro i hi
    exact ite_eq_right (disjoint_left.mp hd hi)
  intro i hi
  have hv := (decoded (g:=g) (P:=P) (h:=h) (s:=s) (τ:=τ) (H:=H)
      (T:=T) (b:=b) (full:=full) hi).2.1
  unfold n
  rw [← hv]
  exact he i hi

end
end R65.Supply.Pins
