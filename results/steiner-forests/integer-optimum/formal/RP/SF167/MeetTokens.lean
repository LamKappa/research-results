import RP.SF167.TokenUnits
namespace R67.Convey
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E] {S B : Finset I}
    {F : Finset E} {w : I → ℚ} {v : I → E → ℚ} {n : ℕ} {i : I} {e : E}

def top (v : I → E → ℚ) (B : Finset I) (e : E) :=
  peak B (fun i => v i e)

structure Capacity (S : Finset I) (F : Finset E) (w : I → ℚ) (v : I → E → ℚ) : Prop where
  nn : ∀ i ∈ S,0 ≤ w i
  cap : ∀ i ∈ S,∀ e ∈ F,0 ≤ v i e
  test : ∀ B ⊆ S,(∑ i ∈ B,w i) ≤ ∑ e ∈ F,top v B e

structure Scale (S : Finset I) (F : Finset E) (w : I → ℚ) (v : I → E → ℚ) (n : ℕ) : Prop where
  pos : (0:ℚ) < n
  items : ∀ i ∈ S,(↑(index n (w i)):ℚ)=(n:ℚ)*w i
  cuts : ∀ B ⊆ S, ∀ e ∈ F,(↑(index n (top v B e)):ℚ)=(n:ℚ)*top v B e
  parts : ∀ i ∈ S,∀ e ∈ F,(↑(index n (v i e)):ℚ)=(n:ℚ)*v i e

omit [DecidableEq I] [DecidableEq E] in
theorem rescale (h : Capacity S F w v) : ∃ n, Scale S F w v n := by
  let A := S.image w ∪ S.biUnion fun i => F.image (v i)
  obtain ⟨n,hn,hv⟩ := scale_integer A
  have h₀ (i) (hi : i ∈ S) (e) (he : e ∈ F) :
      (↑(index n (v i e)):ℚ)=(n:ℚ)*v i e := by
    exact scaled (hv _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ he⟩)) (h.cap _ hi _ he))
  refine ⟨n,by exact_mod_cast hn,fun i hi => scaled (hv _
      (mem_union_left _ (mem_image_of_mem _ hi)) (h.nn _ hi)),?_,h₀⟩
  intro B hb e he
  rcases (show 0 ≤ top v B e from positive ..).eq_or_lt with h0|h0
  · rw [←h0];simp [index,show Rat.floor 0=0 by decide]
  obtain ⟨i,hi,ht⟩ := attained (f:=fun i => v i e) h0
  unfold top
  exact ht ▸ h₀ i (hb hi) e he

def tokens (S : Finset I) (w : I → ℚ) (n : ℕ) :=
   tray S (fun i => index n (w i))
def targets (S : Finset I) (F : Finset E) (w : I → ℚ) (v : I → E → ℚ) (n : ℕ)
    (x : ↥(tokens S w n)) :=
   tray F (fun e => index n (v x.val.1 e))

theorem allocate (h : Capacity S F w v) (hs : Scale S F w v n) :
    ∃ f : ↥(tokens S w n) → E × ℕ, Function.Injective f ∧
        ∀ x, f x ∈ targets S F w v n x := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro t
  let A := t.image fun x => x.val.1
  have ha : A ⊆ S := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (in_tray.mp x.property).1
  have ht : t.card ≤ (tokens A w n).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun x hx => in_tray.mpr ⟨mem_image_of_mem _ hx,(in_tray.mp x.property).2⟩
  have h₁ : (tokens A w n).card ≤ (tokens F (top v A) n).card := by
    apply (Nat.cast_le (α:=ℚ)).mp
    rw [tokens,tokens,tray_cost (w:=w) (fun i hi => hs.items _ (ha hi)),
      tray_cost (hs.cuts A ha)]
    exact mul_le_mul_of_nonneg_left (h.test A ha) hs.pos.le
  refine ht.trans (h₁.trans (card_le_card ?_))
  intro y hy
  obtain ⟨he,h₂⟩ := in_tray.mp hy
  have hp : 0 < top v A y.1 := by
    by_contra! hn
    have h₀ := le_antisymm hn (show 0 ≤ top v A y.1 from positive ..)
    simp [h₀,index,show Rat.floor 0=0 by decide] at h₂
  obtain ⟨i,hi,heq⟩ := attained (f:=fun i => v i y.1) hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine mem_biUnion.mpr ⟨x,hx,in_tray.mpr ⟨he,?_⟩⟩
  rw [heq]
  exact h₂
end
end R67.Convey
