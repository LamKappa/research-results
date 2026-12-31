import RP.SF167.RouteMove
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


def unfoldRoute (d : Device V I Γ) (u : I → ℚ) (b : ℚ) (step : Γ → Action g a) :
    ℕ → V → List Γ → Action g a
  | 0,_,_ => fun _ P => ⟨P,0⟩
  | _+1,_,[] => fun _ P => ⟨P,0⟩
  | fuel+1,x,j::l => fun H P =>
    let turn := attempt d u b step P x j l
    let e := unfoldRoute d u b step fuel turn.target turn.tail H turn.reply.out
    ⟨e.out,turn.reply.ticks + e.ticks⟩

theorem route_run (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hw : Path d x y l) (hs : Spaced b (l.map d.info))
    (hx : Pinned g H P.material x) (hsize : l.length ≤ fuel) :
    let e := unfoldRoute d u b step fuel x l H P
    Advance P e.out (L ∪ S) x y ∧
      charge u P e.out ≤ d.fee l + bonus P x (tags d l) b + 4*b*joinsPaid P e.out ∧
      Bound P e (L ∪ S) κ (n*fuel) := by
  induction fuel generalizing x P l with
  | zero =>
    have h0 := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsize)
    subst l;cases hw
    exact ⟨.nil _ _ _,by simp [charge,joinsPaid,Device.fee,bonus,Visible,tags,allKeys,unfoldRoute],
      Bound.simple (.nil P y _) (Nat.zero_le _) _⟩
  | succ fuel ih =>
    cases l with
    | nil =>
      cases hw
      exact ⟨.nil _ _ _,by simp [charge,joinsPaid,Device.fee,bonus,Visible,tags,allKeys,unfoldRoute],
        Bound.simple (.nil P y _) (Nat.zero_le _) _⟩
    | cons j l =>
      let turn := attempt d u b step P x j l
      have ht := attempt_ok hb he hw hs hx
      have hn : turn.tail.length ≤ fuel := Nat.le_of_lt_succ (ht.shorter.trans_le hsize)
      obtain ⟨ha,hc,hb⟩ := ih ht.path ht.spacing (ht.paid.pin hx) hn
      let e := unfoldRoute d u b step fuel turn.target turn.tail H turn.reply.out
      change Advance P e.out _ _ _ ∧ charge u P e.out ≤ _ + _ * joinsPaid P e.out ∧
        Bound P ⟨e.out,turn.reply.ticks+e.ticks⟩ _ _ _
      refine ⟨ht.paid.next ha,?_,?_⟩
      · rw [← charge_add _ _ turn.reply.out _,← joins_add _ turn.reply.out _]
        change charge u turn.reply.out e.out ≤ d.fee turn.tail +
          bonus turn.reply.out turn.target (tags d turn.tail) b + 4*b*joinsPaid turn.reply.out e.out at hc
        change Move _ _ _ _ _ _ _ _ _ _ _ _ _ turn at ht
        linarith only [hc,ht.cost]
      rw [Nat.mul_succ,Nat.add_comm (n*fuel) n]
      exact ht.budget.next hb

theorem cap_call (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hv : d.Valid (fun _ => none : Memory Γ m) x y f l) :
    Offers g a (L ∪ S) u x y (d.fee l) (4*b) κ (n*f)
      (unfoldRoute d u b step f x l) := by
  intro H P hx
  have hsp := hv.2.1.window.spread (hb.priced l) hb.tax hb.width
  obtain ⟨ha,hc,ht⟩ := route_run hb he hv.1 hsp hx hv.2.2
  have hb' : bonus P x (tags d l) b ≤ b := by
    unfold bonus
    split
    · exact le_rfl
    exact hb.pos
  exact ⟨ha,by linarith only [hc,hb',hb.pos],ht⟩
end
end R67.Parcel.Dispatch
