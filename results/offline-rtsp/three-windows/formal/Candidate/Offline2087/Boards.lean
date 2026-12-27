import Candidate.Offline2087.Catalogue
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent


abbrev Book (C V : Type) := List (Side V × Routes C V)
abbrev Query (C V : Type) := Side V → List (Routes C V)

def childPorts (K : Nat) := K+(K+2)*Rent.threshold
def joinPins (K : Nat) := K+Rent.threshold
def joins (K : Nat) := (K+1)*Rent.threshold

section
variable {C V : Type} (f : Field C V) (K : Nat) (previous : Query C V)
    (book : Book C V) (T : Side V)
def options (f : Field C V) (K : Nat) (previous : Query C V)
    (book : Book C V) (T : Side V) :=
  (choices book (K+1)).flatMap fun parts =>
    let outer := rest T (parts.map Prod.fst)
    (choices (supplies f) (joins K)).flatMap fun cross =>
      (previous outer).map fun w => cross++ (w++parts.flatMap Prod.snd)

variable [DecidableEq V] [DecidableEq C]
def pages (f : Field C V) (N M K : Nat) (previous : Query C V) (S : Side V)
    (book : Book C V) : Book C V :=
  (candidates f S K).flatMap fun T =>
    (Blocks.keep f T N M (joinPins K) (options f K previous book T)).map (Prod.mk T)

def run (f : Field C V) (N M K : Nat) (previous : Query C V) (S : Side V) (n : Nat) :=
  OnlineRTSP.Bit.repeatN (pages f N M K previous S) [] n

def collect (f : Field C V) (N M K : Nat) (previous : Query C V) (S : Side V) :=
  (run f N M K previous S ((land f S).length+1)).map Prod.snd

def Sufficient (f : Field C V) (γ : Rat) (B K : Nat) (p : Query C V) :=
  ∀ S P g, Legal f S P g → P.length ≤ K → g.length ≤ B →
    ∃ h ∈ p S, Fits f S P g h ∧ Attains f g h γ

def Achieved (f : Field C V) (γ : Rat) (g : Routes C V) (p : Post C V)
    (L : List (Rent.Payment V)) (b : Book C V) (T : Side V) :=
  ∃ h, (T,h) ∈ b ∧ Fits f T (doors p g T) (inner T g) h ∧ Charges f γ L (inner T g) h
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V}
    {K Q : Nat} {A B : Rat}

variable {P : Query C V} {N M : Nat} {L : List (Rent.Payment V)}
    {r : Book C V} {γ : Rat} {l : List (Side V)}

theorem choose_all (k : ∀ U∈l, Achieved f γ g p L r U) :
    ∃ ps : Book C V, ps⊆r ∧ ps.map Prod.fst=l ∧ ∀ v∈ps,
      Fits f v.1 (doors p g v.1) (inner v.1 g) v.2 ∧ Charges f γ L (inner v.1 g) v.2 := by
  induction l with
  | nil => exact ⟨[],fun _ m => False.elim (by contradiction),rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨x,m,v,c⟩ := k a (.head _)
    obtain ⟨w,d,q,t⟩ := ih (fun z h => k z (.tail _ h))
    refine ⟨(a,x)::w,List.cons_subset.mpr ⟨m,d⟩,by rw [List.map_cons,q],?_⟩
    intro y n;rcases List.mem_cons.mp n with rfl|h
    · exact ⟨v,c⟩
    · exact t _ h

theorem pages_ok (a : Grid f N M) (m : T∈candidates f S K)
    (u : (doors p g T).length ≤ joinPins K)
    (z : h∈options f K P r T) (v : Fits f T (doors p g T) (inner T g) h)
    (y : Charges f γ L (inner T g) h) :
    Achieved f γ g p L (pages f N M K P S r) T := by
  obtain ⟨b,k,q,d⟩ := (a.retain T (joinPins K) (options f K P r T)).covered _ u _ z v.valid
  exact ⟨b,List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨b,k,rfl⟩⟩,v.trans q,
    fun i => Rat.le_trans (d i) (y i)⟩
end Offline2087.Blocks
