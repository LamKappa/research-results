import ST.Sorted
/-! Conjugation by an ordinary orientation, including its action on the
static star and all 16 choices of protected prefixes. -/
namespace ST.Local

def first (b s : ℕ) := if s = side b then 0 else 1
def arm (b s : ℕ) :=
  if s = fstArm b then 0 else if s = sndArm b then 1
  else if s = other (fstArm b) then 2 else 3

def pick (b : ℕ) : ℕ → ℕ
  | 0 => fstArm b
  | 1 => sndArm b
  | 2 => other (fstArm b)
  | _ => other (sndArm b)

def compose (b i : ℕ) :=
  let x := pick b (fstArm i)
  let y := pick b (sndArm i)
  4*(x%2)+2*(x/2)+y/2

def perm (b i : ℕ) := if i < 8 then compose b i else 8+compose b (2*(i-8))/2

def remap (b h s : ℕ) := if h = 1 then first b s else arm b s

def test (b i s : ℕ) : Bool := decide (
    (s<2 → (first b s = side i ↔ s = side (compose b i))) ∧
    (arm b s = fstArm i ↔ s = fstArm (compose b i)) ∧
    (arm b s = sndArm i ↔ s = sndArm (compose b i)) ∧
    (arm b s = other (fstArm i) ↔ s = other (fstArm (compose b i))) ∧
    (arm b s = other (sndArm i) ↔ s = other (sndArm (compose b i))) ∧
    compose b i < 8 ∧ compose b 0 = b)

set_option maxHeartbeats 2000000 in
theorem orient_ok (b i s : ℕ) (hb : b < 8) (hi : i < 8) (hs : s < 4) :
    test b i s = true := by
  have h : (List.range 8).all (fun x => (List.range 8).all
    fun y => (List.range 4).all (test x y)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h b
    (List.mem_range.mpr hb)) i (List.mem_range.mpr hi)) s (List.mem_range.mpr hs)

theorem compose_bound {b i : ℕ} (hb : b<8) (hi : i<8) : compose b i<8 ∧ compose b 0=b := by
  have t := orient_ok b i 0 hb hi (by decide)
  rw [test,decide_eq_true_eq] at t
  exact t.2.2.2.2.2

theorem perm_bound {b i : ℕ} (hb : b<8) (hi : i<12) : perm b i<12 := by
  unfold perm
  split
  · rename_i t; have := compose_bound hb t;omega
  have := compose_bound (i:=2*(i-8)) hb (by omega); omega

theorem remap_valid (b h s : ℕ) : remap b h s < slotCount h := by
  unfold remap slotCount first arm
  split_ifs <;> decide

theorem reoffer (b i k h s : ℕ) (hb : b<8) (hi : i<12) (hs : s<slotCount h) :
    offer k i h (remap b h s) = offer k (perm b i) h s := by
  have sl : s<4 := by unfold slotCount at hs;split at hs <;>omega
  by_cases u : i<8
  · have m := orient_ok b i s hb u sl
    rw [test,decide_eq_true_eq] at m
    obtain ⟨h1,h2,h3,_,_,hb',_⟩ := m
    simp only [offer,perm,u,ite_true,hb',original,remap]
    split
    · rename_i e
      simp only [slotCount,e,ite_true] at hs
      simp only [h1 hs]
    simp only [h2,h3]
  have t : 2*(i-8)<8 := by omega
  have m := orient_ok b _ s hb t sl
  rw [test,decide_eq_true_eq] at m
  obtain ⟨h1,h2,_,_,_,hb',_⟩ := m
  have aa (j : ℕ) : side (2 * (8 + j/2 - 8)) = side j := by unfold side;omega
  have bb (j : ℕ) : fstArm (2 * (8 + j/2 - 8)) = fstArm j := by unfold fstArm side;omega
  simp only [offer,perm,u,ite_false,show ¬8+compose b (2*(i-8))/2 < 8 by omega,star,
    remap,aa,bb]
  split
  · rename_i e
    simp only [slotCount,e,ite_true] at hs
    simp only [h1 hs]
  simp only [h2]

theorem repiece (b i u v m h s : ℕ) (hb : b<8) (hi : i<8) (hs : s<slotCount h) :
    piece i u v m h (remap b h s) = piece (compose b i) u v m h s := by
  have sl : s<4 := by unfold slotCount at hs;split at hs <;>omega
  have z := orient_ok b i s hb hi sl
  rw [test,decide_eq_true_eq] at z
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := z
  by_cases hh : h = 1
  · subst h
    simp only [slotCount,ite_true] at hs
    simp only [piece,ga,slide,mTerm,nTerm,altTerm,gr,fee,root,deep,remap,ite_true,
      show ¬2 ≤ 1 by decide,false_and,ite_false,h1 hs]
  simp only [piece,ga,slide,mTerm,nTerm,altTerm,gr,fee,root,deep,remap,hh,ite_false,h2,h3,h4,h5]

def reposition (b i : ℕ) := i/8*8 + compose b (i%8)

theorem reposition_le {b i : ℕ} (hb : b<8) (hi : i<128) : reposition b i < 128 := by
  have := compose_bound hb (Nat.mod_lt i (by decide : 0<8))
  unfold reposition;omega

theorem reaction (b i j h s : ℕ) (hb : b<8) (hs : s<slotCount h) :
    action i j h (remap b h s) = action (reposition b i) j h s := by
  have hi := Nat.mod_lt i (by decide : 0<8)
  have := compose_bound hb hi
  have e1 : reposition b i%8=compose b (i%8) := by unfold reposition;omega
  have e2 : reposition b i/8=i/8 := by unfold reposition;omega
  have e3 : reposition b i/32=i/32 := by omega
  rw [action,action,reoffer b _ _ _ _ hb (by omega) hs,repiece b _ _ _ _ _ _ hb hi hs,
    perm,ite_eq_left hi,e1,e2,e3]

variable {E : Type}
def Input.turn (p : Input E) (b : ℕ) : Input E :=
  { p with slot := fun e => remap b (p.depth e) (p.slot e)
           valid := fun _ _ => remap_valid .. }

theorem Input.turn_offer (p : Input E) {b i} (hb : b<8) (hi : i<12) (k : ℕ) :
    (p.turn b).eval (offer k i) = p.eval (offer k (perm b i)) := by
  exact Finset.sum_congr rfl fun e he => by
    dsimp only [turn];rw [reoffer _ _ _ _ _ hb hi (p.valid e he)]

theorem Input.turn_action (p : Input E) {b} (hb : b<8) (i j : ℕ) :
    (p.turn b).eval (action i j) = p.eval (action (reposition b i) j) := by
  exact Finset.sum_congr rfl fun e he => by
    dsimp only [turn];rw [reaction _ _ _ _ _ hb (p.valid e he)]

theorem Gain.turn {p : Input E} {a b : ℝ} (g : Gain p a b) {j : ℕ} (hj : j<8) :
    Gain (p.turn j) a b := by
  refine ⟨g.left,g.right,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [p.turn_offer hj hi];exact g.small _ (perm_bound hj hi)
  · rw [p.turn_offer hj hi];exact g.large _ (perm_bound hj hi)
  simp only [p.turn_action hj]
  exact g.dynamic _ (reposition_le hj hi)

theorem Gain.bound {p : Input E} {a b : ℝ} (g : Gain p a b) (hp : p.Short) :
    (∑ e ∈ p.rows, (beta (p.depth e) : ℝ) * p.price e) ≤
      rate1 * a + rate3 * b := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range 8)
    (fun i => p.eval (offer 1 i)) ⟨0,by simp⟩
  replace hj := Finset.mem_range.mp hj
  apply (g.turn hj).bound_sorted hp
  intro i hi
  have t := compose_bound hj hi
  rw [p.turn_offer hj (by omega : i < 12),p.turn_offer hj (by decide : 0 < 12),
    perm,ite_eq_left hi,perm,ite_eq_left (by decide : 0<8),t.2]
  exact hm _ (Finset.mem_range.mpr t.1)

end ST.Local
