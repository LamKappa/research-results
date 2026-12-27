import Candidate.Offline2087.Allocation
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {l : List (Side V)} {L : List (Rent.Payment V)} {ps : List (Side V × Routes C V)}
    {γ : Rat}
def Charges (f : Field C V) (γ : Rat) (l : List (Rent.Payment V)) (g h : Routes C V) :=
  ∀ i, suffix f h i ≤ suffix f g i+(γ-1)*(total f g-value f.d g l)

omit [DecidableEq V] in
theorem Charges.nil (f : Field C V) (γ : Rat) (l : List (Rent.Payment V)) :
    Charges f γ l [] [] := by
  intro i;change (0:Rat)≤0+(γ-1)*(0-0);grind

omit [DecidableEq V] in
theorem Charges.full (q : Attains f g h γ) (z : value f.d g L=0) :
    Charges f γ L g h := by
  intro i
  have k := q i;unfold spentBefore at k
  rw [z];grind

omit [DecidableEq V] in
theorem Charges.fixed (h : 1≤γ) (f : Field C V) (g : Routes C V)
    (l : List (Rent.Payment V)) : Charges f γ l g g := by
  intro i
  have n : 0≤total f g-value f.d g l := by
    have t : value f.d g l ≤ total f g := value_le ..
    grind
  have := Rat.mul_nonneg (show 0≤γ-1 by grind) n
  grind

omit [DecidableEq V] in
theorem add_suffix (f : Field C V) (g h : Routes C V) (i : C) :
    suffix f (g++h) i=suffix f g i+suffix f h i := sum_append ..

omit [DecidableEq V] [DecidableEq C] in
theorem add_total (f : Field C V) (g h : Routes C V) :
    total f (g++h)=total f g+total f h := sum_append ..

omit [DecidableEq V] in
theorem Charges.append {w : Routes C V} (u : Charges f γ L g h)
    (v : Charges f γ L b w) : Charges f γ L (g++b) (h++w) := by
  intro i
  have p := u i;have t := v i
  have e : value f.d (g++b) L=value f.d g L+value f.d b L := sum_append ..
  rw [add_suffix,add_suffix,add_total,e];grind

omit [DecidableEq V] in
theorem Charges.flat (a : ∀ v ∈ ps, Charges f γ L (inner v.1 g) v.2) :
    Charges f γ L ((ps.map Prod.fst).flatMap (fun s => inner s g)) (ps.flatMap Prod.snd) := by
  induction ps with
  | nil => exact Charges.nil f γ L
  | cons v ps ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    exact (a v (.head _)).append (ih (fun v m => a v (.tail _ m)))

omit [DecidableEq V] in
theorem Charges.transfer (p : g.Perm h) (a : Charges f γ L h b) : Charges f γ L g b := by
  intro i
  have t : total f g=total f h := sum_perm p _
  have s : suffix f g i=suffix f h i := sum_perm p _
  have v : value f.d g L=value f.d h L := sum_perm p _
  rw [s,t,v];exact a i

theorem Charges.combine (k : District T (ps.map Prod.fst)) (n : 1≤γ)
    (a : ∀ v ∈ ps, Charges f γ L (inner v.1 g) v.2) :
    Charges f γ L (inner T g)
      (exterior g T (ps.map Prod.fst)++ps.flatMap Prod.snd) :=
  transfer (k.split g) ((fixed n f _ L).append (flat a))

omit [DecidableEq V] in
theorem Charges.gain (h : Charges f γ L g b) (k : 2≤γ)
    (p : Rent.gain*total f g ≤ value f.d g L) (next : γ-Rent.gain ≤ A) :
    Attains f g b A := by
  have n : 0≤total f g := amount_nn ..
  have v := Rat.mul_nonneg (Rat.le_of_lt Rent.scale.2.2) n
  have t := Rat.mul_le_mul_of_nonneg_left p (show 0≤γ-1 by grind)
  have u := Rat.mul_nonneg (show 0≤γ-2 by grind) v
  have r := Rat.mul_le_mul_of_nonneg_right next n
  intro i;unfold spentBefore
  have := h i;grind
end Offline2087.Blocks
