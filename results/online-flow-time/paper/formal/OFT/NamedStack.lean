module

public import OFT.Uniform
public import OFT.Quarter

/-! A common stack rule on visible natural IDs. Its pullback is a
legal dispatcher on every finite input, with the same behavior on
matching public prefixes. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} {b d : Board ι} {f : ι ↪ ℕ} {β : ℕ} {i y : ι}

theorem Board.mapP (b : Board ι) (f : ι ↪ ℕ) :
    (b.named f).pile.P = b.pile.P.map f := by
  change ((b.live.map f).filter _) = _
  rw [filter_map]
  apply congrArg (Finset.map f)
  apply filter_congr
  intro j hj
  exact iff_of_eq (by simp only [Function.comp_apply,b.name_op f hj,b.name_x f hj])

theorem Board.mapQ (b : Board ι) (f : ι ↪ ℕ) :
    (b.named f).pile.Q = b.pile.Q.map f := by
  change ((b.live.map f).filter _) = _
  rw [filter_map]
  apply congrArg (Finset.map f)
  apply filter_congr
  intro j hj
  exact iff_of_eq (by simp only [Function.comp_apply,b.name_op f hj,b.name_x f hj])

theorem Board.mapC (f : ι ↪ ℕ) (hi : i ∈ b.live) : (b.named f).pile.c (f i) = b.pile.c i :=
  congrArg Cursor.cls (b.name_op f hi)

theorem Board.move_pull (hm : (b.named f).pile.Move β (f y)) : b.pile.Move β y := by
  have hy := hm.mem
  rw [Board.active,Board.name_live,mem_map'] at hy
  have cp (i : ι) (hi : i ∈ b.pile.P) := b.mapC f (Board.mem_P.mp hi).1
  have cq (i : ι) (hi : i ∈ b.pile.Q) := b.mapC f (Board.mem_Q.mp hi).1
  simp only [Pile.Move,Pile.Top,Board.mapP,Board.mapQ,mem_map',card_map,b.mapC f hy] at hm
  rcases hm with ⟨hq,hb,hq',hp'⟩|⟨⟨hp,ht⟩,h'⟩
  · exact Or.inl ⟨hq,hb,
      fun i hi => (hq' _ ((mem_map' _).mpr hi)).trans_eq (cq i hi),
      fun i hi => (hp' _ ((mem_map' _).mpr hi)).trans_eq (cp i hi)⟩
  · exact Or.inr ⟨⟨hp,fun i hi => (ht _ ((mem_map' _).mpr hi)).trans_eq (cp i hi)⟩,
      h'.imp_right fun hq i hi => (hq _ ((mem_map' _).mpr hi)).trans_eq (cq i hi)⟩

theorem named_dispatch {R : Rule ℕ} (r : Dispatch R β) (f : ι ↪ ℕ) : Dispatch (pull R f) β := by
  refine ⟨fun b => (pull_sound r.sound f b).1,?_⟩
  intro b y hy
  have he := pull_eq r.sound b f
  rw [hy,Option.map_some] at he
  exact Board.move_pull (r.2 _ _ he.symm)

variable [Fintype ι] {I : Instance ι} {s : State ι} {u v : ℝ}

theorem Instance.Step.named_inside (e : I.Step s (some y) u) (f : ι ↪ ℕ)
    (hv : s.t < v) (hu : v < u) :
    let b := (I.board s).named f
    let d := (I.board (s.next (some y) v)).named f
    d.pile = b.pile.press (f y) ∧ d.op = b.op := by
  have h := e.inside rfl hv hu
  have eP := congrArg Pile.P h
  have eQ := congrArg Pile.Q h
  have he : ((I.board (s.next (some y) v)).named f).op = ((I.board s).named f).op := by
    simp only [Board.named,board_live,(e.between hv hu).1,(e.between hv hu).2.1]
  refine ⟨?_,he⟩
  apply (Pile.mk.injEq ..).mpr
  refine ⟨?_,?_,?_⟩
  · simp only [Board.mapP]
    exact (Board.mapP _ _).trans ((congrArg (Finset.map f) eP).trans (@Finset.map_insert ι ℕ _ (fun _ _ => Classical.propDecidable _) f y _))
  · simp only [Board.mapQ]
    exact (Board.mapQ _ _).trans ((congrArg (Finset.map f) eQ).trans (@Finset.map_erase ι ℕ (fun _ _ => Classical.propDecidable _) _ f _ y))
  · exact congrArg (fun ops i => Cursor.cls (ops i)) he

theorem named_stack_stable (I : Instance ι) (β : ℕ) (f : ι ↪ ℕ) :
    Stable I (pull (stackRule β) f) := by
  intro s a u v e hr hv hu
  have hs := (dispatch (ι:=ℕ) β).sound
  apply Option.map_injective f.injective
  rw [pull_eq hs]
  have hm := (pull_eq hs (I.board s) f).symm.trans (congrArg (Option.map f) hr)
  cases a with
  | none =>
    apply hs.rest
    rw [Board.name_live,Instance.board_live,(e.between hv hu).1,e.idle rfl,map_empty]
  | some y =>
    have h := (dispatch β).2 _ (f y) hm
    have he := (e.named_inside f hv hu).1
    unfold stackRule
    rw [he,Option.map_some]
    generalize hx : (((I.board s).named f).pile.press (f y)).pick β = z
    cases z with
    | none =>
      have hh := (Pile.pick_spec _ _).1 hx
      rw [h.live] at hh
      exact False.elim (notMem_empty _ (hh ▸ h.mem))
    | some j => exact congrArg some (h.continue (Board.apart _) hx hm).symm

theorem named_esa_stable (I : Instance ι) (f : ι ↪ ℕ) : Stable I (pull esaRule f) := by
  intro s a u v e hr hv hu
  have hs := (esa_dispatch (ι:=ℕ)).sound
  apply Option.map_injective f.injective
  rw [pull_eq hs]
  have hm := (pull_eq hs (I.board s) f).symm.trans (congrArg (Option.map f) hr)
  cases a with
  | none =>
    apply hs.rest
    rw [Board.name_live,Instance.board_live,(e.between hv hu).1,e.idle rfl,map_empty]
  | some y =>
    obtain ⟨he,ho⟩ := e.named_inside f hv hu
    unfold esaRule
    rw [he,ho,Option.map_some]
    exact Pile.small_stays (Board.apart _) hm

end OFT
