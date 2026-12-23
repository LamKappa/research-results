import StaticCore.EraseEdge

namespace OnlineRTSP.Join
open Network

variable {V E : Type} (p : Instance V E) (l : List E) (s : Mask V)

def neg (s : Mask V) : Mask V := fun v => !(s v)
def internal (e : E) := s (p.ends e).1 && s (p.ends e).2
def touches (e : E) := s (p.ends e).1 || s (p.ends e).2
def kept := l.filter (touches p s)
def bridge (f : Mask E) := l.filter (fun i => f i && cross p s i)
def sidePayment (f : Mask E) (w : E → Rat) :=
  bill l (fun i => internal p s i && f i) w
def contributed (x w : E → Rat) :=
  bill l (internal p s) (fun i => x i*w i)

def ValidSide (f : Mask E) :=
  ∀ c : Mask V, (∀ u, s u=false → c u=false) → left p l f c=rhs p c

def OnlyBridge (f : Mask E) (e : E) :=
  ∀ i ∈ l, cross p s i=true → (f i=true ↔ i=e)

def BothSides (p : Instance V E) (l : List E) (s : Mask V) :=
  (∃ i ∈ l, internal p s i=true) ∧ ∃ j ∈ l, internal p (neg s) j=true

def contractedSide (s : Mask V) (v : V) : V → V :=
  fun u => if s u then u else v

theorem flip_flip (s : Mask V) : neg (neg s)=s := by funext v;simp [neg]
theorem flip_cut (p : Instance V E) (s : Mask V) :
    cross p (neg s)=cross p s := cross_flip p s

theorem reverse_both (q : BothSides p l s) : BothSides p l (neg s) := by
  rw [BothSides,flip_flip];exact ⟨q.2,q.1⟩

theorem fewer (q : BothSides p l s) : (kept p l s).length < l.length := by
  obtain ⟨j,m,w⟩ := q.2
  have z : touches p s j=false := by
    simp only [internal,neg,Bool.and_eq_true,Bool.not_eq_true'] at w
    simp [touches,w]
  have h := List.filter_sublist (p:=touches p s) (l:=l)
  have no : l.filter (touches p s) ≠ l := by
    intro eq
    have u : j ∈ l.filter (touches p s) := by rw [eq];exact m
    rw [(List.mem_filter.mp u).2] at z;contradiction
  have b := h.length_le
  exact Nat.lt_of_le_of_ne b (fun e => no (h.eq_of_length e))

theorem kept_in : kept p l s ⊆ l := fun _ h => (List.mem_filter.mp h).1

theorem side_eq (c : Mask V) (f : ∀ a, s a=false → c a=false) {e : E}
    (h : touches p s e=false) : cross p c e=false := by
  have a := f (p.ends e).1
  have b := f (p.ends e).2
  unfold touches at h;unfold cross
  grind

theorem kept_parity {c : Mask V} (f : ∀ a, s a=false → c a=false) (mask : Mask E) :
    left p (kept p l s) mask c = left p l mask c := by
  rw [kept,restrict_parity]
  apply toggle_agree
  intro e _
  simp only
  cases eq : touches p s e with
  | true => simp
  | false =>
    have h := side_eq p s c f eq
    rw [h];simp

theorem merge_color (v : V) (c : Mask V) {e : E} (k : touches p s e=false) :
    cross (Contract p (contractedSide s v)) c e=false := by
  rw [contracted_cut]
  unfold touches at k
  simp only [cross,Function.comp_apply,contractedSide]
  grind

theorem side_feasible {x : E → Rat} (h : Feasible p l x) (v : V) :
    Feasible (Contract p (contractedSide s v)) (kept p l s) x := by
  refine ⟨fun _ k => h.nn _ (kept_in p l s k),?_⟩
  intro c k
  have prev := (contract_feasible h (contractedSide s v)).odd c k
  rw [kept,restrict_cost]
  apply Rat.le_trans prev
  apply sumOn_mono
  intro e _
  cases a : touches p s e with
  | true => simp [chooseOn,a]
  | false => simp [chooseOn,a,merge_color p s v c a]

theorem recover_side {v : V} (off : s v=false) {f : Mask E}
    (sol : Solves (Contract p (contractedSide s v)) (kept p l s) f) :
    ValidSide p l s f := by
  intro c hc
  have fixed : (c ∘ contractedSide s v)=c := by
    funext i
    have z := hc v off
    have a := hc i
    simp only [Function.comp_apply,contractedSide];grind
  have h := sol c
  rw [contracted,fixed] at h
  change left p (kept p l s) f (c ∘ contractedSide s v)=_ at h
  rwa [fixed,kept_parity p l s hc] at h

theorem crossed {f : Mask E} (ok : ValidSide p l s f) (o : rhs p s=true) :
    bridge p l s f ≠ [] := by
  have e := ok s (fun _ v => v)
  rw [o] at e
  obtain ⟨i,m,t⟩ := toggle_witness e
  have b : i ∈ bridge p l s f := List.mem_filter.mpr ⟨m,t⟩
  intro nil;rw [nil] at b;contradiction

theorem unique_cross {f : Mask E} {e : E} (u : bridge p l s f=[e]) :
    OnlyBridge p l s f e := by
  intro i m x
  have z : i ∈ bridge p l s f ↔ i=e := by rw [u];simp
  simpa [bridge,m,x] using z

end OnlineRTSP.Join
