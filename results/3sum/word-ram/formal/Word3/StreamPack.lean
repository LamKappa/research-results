import Word3.StreamBounds

/-! An explicit input representation containing only address metadata and
    the two compact, signed operand slabs. Empty alphabets and depth zero are
    included. No per-frequency padded data appear in the representation. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I : Store} {s w l a b c R d g p q z X Y F N u v f t : ℕ}
    {T : Spec a b c R} {x : Fin F → Vec a d} {y : Fin F → Vec b d}

def vecWord {a : ℕ} : {d : ℕ} → Vec a d → ℕ → ℤ
  | 0, x, _ => x (fun i => Fin.elim0 i)
  | j+1, x, k => if ha : 0 < a then x (digits ha (j+1) k) else 0

theorem vecWord_at (v : Vec a d) (i : Index a d) : vecWord v (offset i) = v i := by
  cases d with
  | zero =>
    unfold vecWord
    exact congrArg v (Subsingleton.elim _ _)
  | succ d =>
    have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) (i 0).isLt
    simp [vecWord, ha, digits_offset]

theorem vecWord_bound {v : Vec a d} (hv : Bounded v X) (i : ℕ) :
    (vecWord v i).natAbs ≤ X := by
  cases d with
  | zero => exact hv _
  | succ d =>
    rw [vecWord]
    split
    · exact hv _
    · exact Nat.zero_le _

def slabWord (x : Fin F → Vec a d) (i : ℕ) :=
  if h : i / a^d < F then vecWord (x ⟨i/a^d,h⟩) (i % a^d) else 0

theorem slabWord_at (x : Fin F → Vec a d) (i : Fin F) (j : Index a d) :
    slabWord x (i.val*a^d+offset j) = x i j := by
  have hj := offset_lt j
  have hpos : 0 < a^d := by omega
  have hdiv : (i.val*a^d+offset j)/a^d = i.val := by
    rw [Nat.mul_comm i.val _, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  rw [slabWord]
  split
  · rename_i h
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, vecWord_at,
      show (⟨_,h⟩ : Fin F) = i from Fin.ext hdiv]
  · omega

theorem slabWord_bound (hx : SlabCap x X) (i : ℕ) : (slabWord x i).natAbs ≤ X := by
  rw [slabWord]
  split
  · exact vecWord_bound (hx _) _
  · exact Nat.zero_le _

def headerWord (R d F a b : ℕ) : ℕ → ℤ
  | 0 => d
  | 1 => 29
  | 2 => ↑(29+R^d : ℕ)
  | 3 => ↑(29+2*R^d : ℕ)
  | 16 => F
  | 17 => leftBase R d
  | 18 => rightBase R d F a
  | 19 => outBase R d F a b
  | _ => 0

def initial (R : ℕ) (x : Fin F → Vec a d) (y : Fin F → Vec b d) : Store :=
  fun i =>
    if i < 29 then headerWord R d F a b i
    else if leftBase R d ≤ i ∧ i < rightBase R d F a then slabWord x (i-leftBase R d)
    else if rightBase R d F a ≤ i ∧ i < outBase R d F a b then slabWord y (i-rightBase R d F a)
    else 0

theorem initial_header (R : ℕ) (x : Fin F → Vec a d) (y : Fin F → Vec b d) :
    Header R d F 29 (leftBase R d) (rightBase R d F a) (outBase R d F a b) (initial R x y) := by
  constructor
  · simp [Controls,initial,headerWord]
  · simp [initial,headerWord]
  · simp [initial,headerWord]
  · simp [initial,headerWord]
  · simp [initial,headerWord]

theorem initial_left (R : ℕ) (x : Fin F → Vec a d) (y : Fin F → Vec b d) :
    Slab (initial R x y) (leftBase R d) x := by
  intro i j
  have hh := block_lt i.isLt (offset_lt j)
  have hlo : 29 ≤ leftBase R d := by unfold leftBase; omega
  have hz : leftBase R d+i.val*a^d+offset j < rightBase R d F a := by unfold rightBase; omega
  unfold initial
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, hz⟩, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact slabWord_at _ _ _

theorem initial_right (R : ℕ) (x : Fin F → Vec a d) (y : Fin F → Vec b d) :
    Slab (initial R x y) (rightBase R d F a) y := by
  intro i j
  have hh := block_lt i.isLt (offset_lt j)
  have hlo : 29 ≤ rightBase R d F a := by unfold rightBase leftBase; omega
  have hz : rightBase R d F a+i.val*b^d+offset j < outBase R d F a b := by unfold outBase; omega
  unfold initial
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, hz⟩,
    Nat.add_assoc, Nat.add_sub_cancel_left]
  exact slabWord_at _ _ _

theorem initial_outside (R c : ℕ) (x : Fin F → Vec a d) (y : Fin F → Vec b d) :
    ∀ i ≥ space R d F a b c, initial R x y i = 0 := by
  intro i hi
  unfold space at hi
  rw [Nat.mul_add F, Nat.mul_add F] at hi
  unfold initial outBase rightBase leftBase
  split_ifs <;> first | rfl | omega

theorem initial_fits (hR : 1 < R) (hsw : space R d F a b c ≤ w)
    (hF : F ≤ w) (hx : SlabCap x X) (hy : SlabCap y Y) (hX : X ≤ w) (hY : Y ≤ w) :
    Fits w (initial R x y) := by
  have hd := fit_depth hR d
  unfold space at hsw
  rw [Nat.mul_add F, Nat.mul_add F] at hsw
  intro i
  unfold initial
  split
  · unfold headerWord outBase rightBase leftBase
    split <;> (try simp only [Int.natAbs_natCast]) <;> omega
  · split
    · exact (slabWord_bound hx _).trans hX
    · split
      · exact (slabWord_bound hy _).trans hY
      · exact Nat.zero_le _

theorem physical (hN : 2 ≤ N) (hR : 1 < R) (hlen : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : SlabCap x X) (hy : SlabCap y Y) (hX : X ≤ N^u) (hY : Y ≤ N^v)
    (T : Spec a b c R) (I : Store) (l : ℕ) :
    let s := space R d F a b c
    let w := N^T.width t f u v
    let m := initial R x y
    T.program.size ≤ w ∧ s ≤ w ∧ Fits w m ∧
      ∃ n, Run I l s w T.program m n (T.ticks d F) ∧ Fits w n ∧
        T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
        Slab n (outBase R d F a b) (fun i => T.value (x i) (y i)) ∧
        Header R d F 29 (leftBase R d) (rightBase R d F a) (outBase R d F a b) n ∧
        Keeps 29 (R^d) (outBase R d F a b) (F*c^d) m n := by
  let w := N^T.width t f u v
  obtain ⟨ht,hs,hfreq,hw⟩ := T.width_ok hN hR hlen hF hX hY (le_refl w)
  obtain ⟨_, h1, h2, _⟩ := hw.inputs hR
  have hfit := initial_fits hR hs hfreq hx hy h1 h2
  obtain ⟨n,hr,hn,hout,hframe⟩ := program_run (I := I) (l := l)
    (packed_layout _ _ _ _ _ _) hR hs hfreq hw (initial_header R x y)
    (initial_left R x y) (initial_right R x y) hx hy
  exact ⟨ht,hs,hfit,n,hr,hr.safe hfit,T.ticks_bound hR _ _,hout,hn,hframe⟩

end Word3.Stream
