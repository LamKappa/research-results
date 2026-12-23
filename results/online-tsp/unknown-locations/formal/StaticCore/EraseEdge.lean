import StaticCore.JoinProblem

namespace OnlineRTSP.Join
open Network

variable {V E : Type}

theorem toggle_perm {a b : List E} (h : a.Perm b) (f : Mask E) :
    toggle a f=toggle b f := by
  induction h with
  | nil => rfl
  | cons i p ih => rw [toggle_cons,toggle_cons,ih]
  | swap i j l =>
    simp only [toggle_cons]
    rw [←Bool.xor_assoc,Bool.xor_comm (f j) (f i),Bool.xor_assoc]
  | trans _ _ a b => exact a.trans b

def Property (V : Type) (l : List E) :=
  ∀ (p : Instance V E) (x w : E → Rat),
    l.Nodup → Feasible p l x → (∀ i ∈ l, 0 ≤ w i) → Affordable p l w (weight l x w)
def Shorter (V : Type) (l : List E) :=
  ∀ u : List E, u.length < l.length → Property V u

variable [DecidableEq E] {p : Instance V E} {l : List E} {x w : E → Rat} {e : E}

theorem without {e : E} (h : e ∈ l) : (l.erase e).length < l.length := by
  have m := (List.perm_cons_erase h).length_eq
  rw [List.length_cons] at m;omega

theorem in_previous {e : E} {z : E} (h : z ∈ l.erase e) : z ∈ l := List.mem_of_mem_erase h

theorem pop_sum (m : e ∈ l) (f : E → Rat) :
    sumOn l f=f e+sumOn (l.erase e) f := sum_perm (List.perm_cons_erase m) f

theorem pop_cost (m : e ∈ l) (a : Mask E) (x : E → Rat) :
    bill l a x=chooseOn a x e + bill (l.erase e) a x := pop_sum m _

theorem pop_weight (m : e ∈ l) (x w : E → Rat) :
    weight l x w = x e*w e + weight (l.erase e) x w := pop_sum m _

theorem gone (nd : l.Nodup) (m : e ∈ l) :
    ∀ i ∈ l.erase e, i≠e := by
  have t := (List.nodup_cons.mp ((List.perm_cons_erase m).nodup_iff.mp nd)).1
  intro i p a;subst i;contradiction

def edit (g : Mask E) (e : E) (b : Bool) : Mask E := fun i => if i=e then b else g i

theorem edit_cost (nd : l.Nodup) (m : e ∈ l) (a : Mask E) (w : E → Rat) (b : Bool) :
    bill l (edit a e b) w = (if b then w e else 0)+bill (l.erase e) a w := by
  rw [pop_cost m]
  have k : bill (l.erase e) (edit a e b) w=bill (l.erase e) a w := by
    apply sumOn_congr;intro i h;simp only [chooseOn,edit,gone nd m _ h,ite_false]
  rw [k,chooseOn,edit,ite_eq_left rfl]

theorem edit_parity (nd : l.Nodup) (m : e ∈ l) (a : Mask E) (b : Bool) (c : Mask V) :
    left p l (edit a e b) c = ((b && cross p c e) ^^ left p (l.erase e) a c) := by
  unfold left
  rw [toggle_perm (List.perm_cons_erase m),toggle_cons]
  have k : toggle (l.erase e) (fun i => edit a e b i && cross p c i) =
      toggle (l.erase e) (fun i => a i && cross p c i) := by
    apply toggle_agree;intro i h;simp only [edit,gone nd m _ h,ite_false]
  rw [k,edit,ite_eq_left rfl]

theorem drop_zero (nd : l.Nodup) (m : e ∈ l) (h : Feasible p l x)
    (n : ∀ i ∈ l, 0 ≤ w i) (ih : Shorter V l)
    (z : x e=0 ∨ (p.ends e).1=(p.ends e).2) : Affordable p l w (weight l x w) := by
  have next : Feasible p (l.erase e) x := by
    refine ⟨fun _ t => h.nn _ (in_previous t),?_⟩
    intro c k
    have b := h.odd c k
    rw [pop_cost m] at b
    have a : chooseOn (cross p c) x e=0 := by
      rcases z with eq|eq
      · simp [chooseOn,eq]
      · simp [chooseOn,cross,eq]
    rwa [a,Rat.zero_add] at b
  obtain ⟨f,t,c⟩ := ih _ (without m) p x w (nd.erase _) next (fun _ a => n _ (in_previous a))
  refine ⟨edit f e false,?_,?_⟩
  · intro a;rw [edit_parity nd m,t a];simp
  · rw [edit_cost nd m,pop_weight m]
    have a := Rat.mul_nonneg (h.nn _ m) (n _ m)
    simp only [Bool.false_eq_true,ite_false];grind

variable [DecidableEq V]
def pin (u v : V) (i : V) := if i=u then v else i
def point (u : V) : Mask V := fun i => decide (i=u)

omit [DecidableEq E] in
theorem join_contraction {g : List E} {f : Mask E} {u v : V}
    (s : Solves (Contract p (pin u v)) g f) (c : Mask V) (eq : c u=c v) :
    left p g f c=rhs p c := by
  have t := s c
  rw [contracted] at t
  have fix : (c ∘ (pin u v))=c := by
    funext i
    by_cases a : i=u <;> simp [pin,a,eq]
  rw [fix] at t
  change left p g f (c ∘ (pin u v)) = _ at t
  rwa [fix] at t

omit [DecidableEq E] in
theorem restore_contraction {g : List E} {f : Mask E} {u v : V} (ne : u ≠ v)
    (s : Solves (Contract p (pin u v)) g f) :
    ∃ b : Bool, ∀ c : Mask V,
      ((b && (c u ^^ c v)) ^^ left p g f c)=rhs p c := by
  let m := point u
  have z : m u=true := by simp [m,point]
  have t : m v=false := by simp [m,point,Ne.symm ne]
  refine ⟨left p g f m ^^ rhs p m,?_⟩
  intro c
  by_cases eq : c u=c v
  · rw [join_contraction s c eq,eq];simp
  · have test : (c u ^^ m u)=(c v ^^ m v) := by rw [z,t];grind
    have e := join_contraction s (fun x => c x ^^ m x) test
    rw [left_plus,rhs_plus] at e
    grind

theorem drop_big (nd : l.Nodup) (m : e ∈ l) (h : Feasible p l x)
    (n : ∀ i ∈ l, 0 ≤ w i) (ih : Shorter V l)
    (ne : (p.ends e).1≠(p.ends e).2) (price : 1 ≤ x e) :
    Affordable p l w (weight l x w) := by
  let r := pin (p.ends e).1 (p.ends e).2
  let q := Contract p r
  have ok := contract_feasible h r
  have next : Feasible q (l.erase e) x := by
    refine ⟨fun _ t => h.nn _ (in_previous t),?_⟩
    intro c k
    have u : 1 ≤ bill l (cross q c) x := ok.odd c k
    rw [pop_cost m] at u
    have b : cross q c e=false := by simp [q,Contract,r,pin,cross,Ne.symm ne]
    simpa [chooseOn,b,Rat.zero_add] using u
  obtain ⟨f,t,c⟩ := ih _ (without m) q x w (nd.erase _) next (fun _ a => n _ (in_previous a))
  obtain ⟨b,back⟩ := restore_contraction ne t
  refine ⟨edit f e b,?_,?_⟩
  · intro a;rw [edit_parity nd m];exact back a
  · have d := n e m
    have u := Rat.mul_le_mul_of_nonneg_right price d
    rw [edit_cost nd m,pop_weight m];grind

end OnlineRTSP.Join
