import Candidate.Offline2087.ZeroCut
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

def initial : Rat := 10*(bucket+1)
def ratio (n : Nat) := max targetGamma (initial-(n:Rat)*Rent.gain)
def rounds : Nat := 20000015826100000000000
theorem finish : ratio rounds=targetGamma := by decide +kernel
theorem start : ratio 0=initial := by decide +kernel
theorem low (n : Nat) : 2≤targetGamma ∧ targetGamma≤ratio n := by
  exact ⟨by decide +kernel,by unfold ratio;grind⟩
theorem step (n : Nat) : ratio n - Rent.gain ≤ ratio (n+1) := by
  have t := Rent.scale.2.2
  unfold ratio
  rw [Rat.natCast_add,Rat.natCast_ofNat]
  grind

section
variable {C V : Type} [DecidableEq V] [DecidableEq C]
abbrev Methods (C V : Type) := Nat → Query C V
def Offers (f : Field C V) (S : Side V) (p : Post C V) (g : Routes C V)
    (R : List (Routes C V)) (a : Rat) :=
  ∃ h∈R, Fits f S p g h ∧ Attains f g h a
def LocalMethod (f : Field C V) (B : Nat) (D : Methods C V) :=
  ∀ K S p g, Legal f S p g → p.length≤K → g.length≤B → p≠[] →
    ∃ a, Survey f S K a ∧
      (sumOn a.tree (fare a.d)≤2*total f g → Offers f S p g (D K S) initial) ∧
      (sumOn a.tree (fare a.d)≤2*precision*total f g → Offers f S p g (D K S) targetGamma)

def layer (f : Field C V) (N M : Nat) (D : Methods C V) (P : Option (Methods C V))
    (K : Nat) (S : Side V) : List (Routes C V) :=
  D K S ++ match P with
    | none => []
    | some prev => collect f N M K (prev (childPorts K)) S

def wave (f : Field C V) (N M : Nat) (D : Methods C V) (P : Option (Methods C V)) :
    Nat → Query C V
  | 0 => fun _ => [[]]
  | k+1 => fun S => []::(layer f N M D P (k+1) S ++ zero f (k+1) (wave f N M D P k) S)

def improve (f : Field C V) (N M : Nat) (D : Methods C V) : Nat → Methods C V
  | 0 => wave f N M D none
  | n+1 => wave f N M D (some (improve f N M D n))

def Previous (f : Field C V) (B : Nat) (P : Option (Methods C V)) (n : Nat) :=
  match P with
  | none => n=0
  | some prev => ∃ m, n=m+1 ∧ ∀ K, Sufficient f (ratio m) B K (prev K)
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V}
    {K Q : Nat} {A : Rat}
variable {P : Query C V} {B N M : Nat} {L : List (Rent.Payment V)}
     {γ : Rat} {l : List (Side V)} {a : Ground V}

variable {R : List (Routes C V)} {D : Methods C V} {V₀ : Option (Methods C V)} {n : Nat}

omit [DecidableEq V] in
theorem Attains.weaken (h : Attains f g b A) (k : A≤γ) : Attains f g b γ := by
  have t := Rat.mul_le_mul_of_nonneg_right k (show 0≤total f g from amount_nn ..)
  intro i;have := h i;grind

theorem Offers.included (h : Offers f S p g R A)
    {R' : List (Routes C V)} (k : R⊆R') (u : A≤γ) : Offers f S p g R' γ := by
  obtain ⟨w,v,b,q⟩ := h
  exact ⟨_,k v,b,q.weaken u⟩

theorem Legal.empty (h : Legal f S [] g) : g=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e v
  have a := h.connected e.1 (fun _ => false) (fun _ m => by contradiction) (fun _ _ => rfl)
    e.2 (inpaint v)
  exact Bool.noConfusion a.1

theorem Legal.trivial (h : Legal f S [] g) {R : List (Routes C V)}
    (n : []∈R) (γ : Rat) : Offers f S [] g R γ := by
  have e := h.empty;subst g
  refine ⟨[],n,h.fits,?_⟩
  intro i;change (0:Rat)≤γ*0-(0-0);grind

theorem wave_ok (w : Grid f N M) (d : LocalMethod f B D) (old : Previous f B V₀ n)
    (K : Nat) : Sufficient f (ratio n) B K (wave f N M D V₀ K) := by
  induction K with
  | zero =>
    intro S p g h b _
    have z := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)
    subst p
    exact h.trivial (.head _) _
  | succ K ih =>
    intro S p g h b len
    rw [wave]
    by_cases nil : p=[]
    · subst p;exact h.trivial (.head _) _
    obtain ⟨a,s,crude,direct⟩ := d _ _ _ _ h b len nil
    have m : Rent.localIn a.xs g := by rw [s.points];exact h.inside w.toRegular
    have al := Ground.alternatives s.good m
    obtain ⟨p₀,p₁⟩ := low n
    rcases al with ⟨z,t,e⟩|⟨small,k⟩
    · obtain ⟨u,v,y⟩ := s.split t w.toRegular
      obtain ⟨r,q,c,o⟩ := bisect h b len ih (by grind) e u v y (s.legal t)
      exact ⟨r,.tail _ (List.mem_append_right _ q),c,o⟩
    · rw [s.cost] at small k
      have base {a : Rat} (z : Offers f S p g (D (K+1) S) a) (c : a≤ratio n) :
          Offers f S p g ([]::(layer f N M D V₀ (K+1) S ++ zero f (K+1) (wave f N M D V₀ K) S))
            (ratio n) :=
        z.included (fun _ m => .tail _ (List.mem_append_left _ (List.mem_append_left _ m))) c
      rcases k with e|⟨l,t⟩
      · exact base (direct (by rw [s.cost];exact e)) p₁
      cases V₀ with
      | none =>
        have z : n=0 := old
        exact base (crude (by rw [s.cost];exact small)) (by rw [z,start];exact Rat.le_refl)
      | some prev =>
        obtain ⟨j,q,k⟩ := (show ∃ m, n=m+1 ∧ ∀ K, Sufficient f (ratio m) B K (prev K) from old)
        have tr : Trial f B N M (K+1) S p g a l (ratio j) (prev (childPorts (K+1))) :=
          ⟨w,h,b,len,s,t,Rat.le_trans (low j).1 (low j).2,k _⟩
        obtain ⟨y,u,v,r⟩ := tr.improved (A:=ratio n) (by rw [q];exact step j)
        exact ⟨y,.tail _ (List.mem_append_left _ (List.mem_append_right _ u)),v,r⟩

theorem improve_ok (w : Grid f N M) (d : LocalMethod f B D) (n : Nat) :
    ∀ K, Sufficient f (ratio n) B K (improve f N M D n K) := by
  induction n with
  | zero => exact wave_ok w d (V₀:=none) (n:=0) rfl
  | succ n ih =>
    exact wave_ok w d (V₀:=some (improve f N M D n)) (n:=n+1) ⟨n,rfl,ih⟩

theorem all_steps (w : Grid f N M) (d : LocalMethod f B D) (K : Nat) :
    Sufficient f targetGamma B K (improve f N M D rounds K) := by
  have h := improve_ok w d rounds K
  rw [finish] at h;exact h
end Offline2087.Blocks
