import Candidate.PatchWalk
namespace OnlineRTSP.Network
open Join
variable {V : Type} {k g : Graph V} {x y : V} {l : List V} {c : V → Bool}

theorem flip_path (c : V → Bool) (x : V) (l : List V) :
    flips c (moves x l)=(c x ^^ c (endpoint x l)) := by
  induction l generalizing x with
  | nil => simp [moves,endpoint,flips,empty_toggle]
  | cons a l ih =>
    rw [moves,endpoint,flips_at,ih]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) (c x) (c a) (c (endpoint a l))

theorem same_color {r : V} {vs : List V} (h : Covers vs [r] g)
    (b : ConstantOn c g) (v : V) (m : v ∈ vs) : c v=c r := by
  cases e : c r with
  | true => exact h c (by simp [e]) b v m
  | false =>
    have u : ConstantOn (fun i => !(c i)) g := fun x a => by dsimp only;rw [b x a]
    have t := h (fun i => !(c i)) (by simp [e]) u v m
    simpa using t

theorem flat_concat {A : Type} {l : List A} {f : A → Graph V} :
    ConstantOn c (l.flatMap f) ↔ ∀ p ∈ l, ConstantOn c (f p) := by
  constructor
  · exact fun h p m e u => h e (List.mem_flatMap.mpr ⟨p,m,u⟩)
  · intro h e q
    obtain ⟨p,m,u⟩ := List.mem_flatMap.mp q
    exact h p m e u

theorem flip_image (c v : V → Bool) (g : Graph V) (r : Edge V → Graph V)
    (h : ∀ e ∈ g, flips c (r e)=(v e.1 ^^ v e.2)) :
    flips c (g.flatMap r)=flips v g := by
  induction g with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,flips_add,h a (.head _),ih (fun e m => h e (.tail _ m)),flips_at]

structure Substitute (K : Graph V) (input : Graph V) (f : V → V)
    (r : Edge V → Graph V) : Prop where
  parity : ∀ c, ConstantOn c K → ∀ e ∈ input, flips c (r e)=(c (f e.1) ^^ c (f e.2))

theorem Substitute.path {K : Graph V} {f : V → V} {r : Edge V → Graph V}
    (h : Substitute K (moves x l) f r) (c : V → Bool) (same : ConstantOn c K) :
    flips c ((moves x l).flatMap r)=(c (f x) ^^ c (f (endpoint x l))) :=
  (flip_image c (fun v => c (f v)) _ r (h.parity c same)).trans (flip_path ..)

theorem Substitute.constant {K : Graph V} {f : V → V} {r : Edge V → Graph V}
    (h : Substitute K (moves x l) f r) (c : V → Bool) (same : ConstantOn c K)
    (flat : ConstantOn c ((moves x l).flatMap r)) :
    ∀ i ∈ x::l, c (f i) = c (f x) := by
  have t : ConstantOn (fun v => c (f v)) (moves x l) := by
    intro e p
    have q := h.parity c same e p
    rw [flips_flat (flat_concat.mp flat e p)] at q;grind
  exact (unchanged _ t).2

theorem lifted_walk [DecidableEq V] (d : Space V) {targets : List V} {o : V} (_root : o ∈ targets)
    (matchCost : ∀ c, ConstantOn c k → flips c g=false)
    (covers : ∀ c, ConstantOn c k → ConstantOn c g → ∀ v ∈ targets, c v=c o) :
    ∃ path, endpoint o path=o ∧ targets ⊆ o::path ∧
      length d o path ≤ sumOn g (fare d) + 2*sumOn k (fare d) := by
  apply patch_closed d _ matchCost
  intro c h same x m
  obtain ⟨left,right⟩ := (constant_join ..).mp same
  rw [covers c right left x m];exact h o (.head _)

end OnlineRTSP.Network
