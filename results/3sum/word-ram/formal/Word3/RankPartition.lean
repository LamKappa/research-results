import Word3.RankPlanMean

/-!
Reindex an ordinary label bucket by the ordinal of its first member.
A candidate addresses p times the number of keys, without addressing
the entire ambient space. The identifiers are local to one side and
are used only for its A/B grouping, never as additive coordinates.
-/

namespace Word3.Rank.Partition
open Finset
variable {A T : Type} {s : Finset A} {tag : A → T} {key : A → ℕ}
variable {N n p d : ℕ} {R : ℕ → ℕ} {j : ℕ}

structure Codes (s : Finset A) (tag : A → T) (key : A → ℕ) (N : ℕ) : Prop where
  bound : ∀ i ∈ s, key i < N
  exact : ∀ i ∈ s, ∀ j ∈ s, key i = key j ↔ tag i = tag j

theorem singleton_codes (s : Finset A) (tag : A → T) (h : ∀ i j, tag i = tag j) :
    Codes s tag (fun _ => 0) s.card :=
  ⟨fun i hi => card_pos.mpr ⟨i,hi⟩,fun i _ j _ => ⟨fun _ => h i j,fun _ => rfl⟩⟩

def joint (p : ℕ) (a b : A → ℕ) (i : A) := a i * p + b i

theorem joint_unique {p a b c d : ℕ} (hb : b < p) (hd : d < p) :
    a*p+b = c*p+d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hm := congrArg (fun n => n % p) h
    simp only [Nat.add_comm (_*p),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hd] at hm
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega),hm⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem joint_bound {p a b : ℕ} (ha : a < N) (hb : b < p) : a*p+b < N*p := by
  have h := Nat.mul_le_mul_right p ha
  rw [Nat.succ_mul] at h
  omega

theorem Codes.extend [Fact p.Prime] (hk : Codes s tag key N)
    (x : A → Dig p d) (r : Row p d) :
    Codes s (refineTag tag x r) (joint p key (fun i => (r (x i)).val)) (N*p) := by
  constructor
  · exact fun i hi => joint_bound (hk.bound i hi) (ZMod.val_lt _)
  intro i hi j hj
  rw [joint,joint,joint_unique (ZMod.val_lt _) (ZMod.val_lt _),hk.exact i hi j hj,
    (ZMod.val_injective p).eq_iff]
  simp [refineTag]

theorem Codes.aScore_eq [DecidableEq A] [DecidableEq T] (h : Codes s tag key N) :
    aScore s key = aScore s tag := by
  unfold aScore collisions
  congr 1
  apply filter_congr
  intro i hi
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  rw [h.exact i.1 ha i.2 hb]

theorem Codes.bScore_eq [Fact p.Prime] [DecidableEq T] (h : Codes s tag key N)
    (x : A → Dig p d) (k : ℕ) : bScore s x key k = bScore s x tag k := by
  have he : within s key k = within s tag k := by
    unfold within
    apply filter_congr
    intro u hu
    apply forall_congr'
    intro i
    exact forall_congr' fun j => h.exact _ (mem_tuples.mp hu i) _ (mem_tuples.mp hu j)
  rw [bScore,bScore,he]

theorem score_insert [DecidableEq A] {x : A} (hx : x ∉ s) (key : A → ℕ) :
    aScore (insert x s) key = aScore s key + 2*(fiber s key (key x)).card := by
  unfold aScore collisions
  rw [card_filter,card_filter,sum_product,sum_product,sum_insert hx,sum_insert hx]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,zero_add]
  simp_rw [sum_insert hx]
  rw [sum_add_distrib]
  have h₁ : (∑ j ∈ s, if x ≠ j ∧ key x = key j then 1 else 0) =
      (fiber s key (key x)).card := by
    rw [fiber,card_filter]
    apply sum_congr rfl
    intro j hj
    have hn : x ≠ j := by rintro rfl;contradiction
    simp [hn,eq_comm]
  have h₂ : (∑ i ∈ s, if i ≠ x ∧ key i = key x then 1 else 0) =
      (fiber s key (key x)).card := by
    rw [fiber,card_filter]
    apply sum_congr rfl
    intro i hi
    have hn : i ≠ x := by rintro rfl;contradiction
    simp [hn]
  rw [h₁,h₂]
  omega

structure Reps (occupied : Finset ℕ) (R : ℕ → ℕ) (n N : ℕ) : Prop where
  range : ∀ j ∈ occupied, n ≤ R j ∧ R j < N
  inj : Set.InjOn R ↑occupied

def indexNext (occupied : Finset ℕ) (R : ℕ → ℕ) (j n : ℕ) : ℕ → ℕ :=
  if j ∈ occupied then R else Function.update R j n

theorem reps_update {o : Finset ℕ} (hr : Reps o R (n+1) N) (hn : n < N) (j : ℕ) :
    Reps (insert j o) (indexNext o R j n) n N ∧
    ∀ i ∈ o, indexNext o R j n i = R i := by
  by_cases hj : j ∈ o
  · rw [indexNext,ite_eq_left hj,insert_eq_of_mem hj]
    exact ⟨⟨fun i hi => ⟨Nat.le_of_succ_le (hr.range i hi).1,(hr.range i hi).2⟩,hr.inj⟩,
      fun _ _ => rfl⟩
  rw [indexNext,ite_eq_right hj]
  have old (i) (hi : i ∈ o) : Function.update R j n i = R i :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  refine ⟨⟨?_,?_⟩,old⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · simp [hn]
    · rw [old i h]
      exact ⟨Nat.le_of_succ_le (hr.range i h).1,(hr.range i h).2⟩
  intro a ha b hb he
  rcases mem_insert.mp ha with rfl|ha2 <;> rcases mem_insert.mp hb with rfl|hb2
  · rfl
  · rw [Function.update_self,old _ hb2] at he
    have := hr.range _ hb2
    omega
  · rw [old _ ha2,Function.update_self] at he
    have := hr.range _ ha2
    omega
  · rw [old _ ha2,old _ hb2] at he
    exact hr.inj ha2 hb2 he

theorem Reps.codes {key : A → ℕ} (hr : Reps (s.image key) R n N) :
    Codes s key (R ∘ key) N := by
  have mem (i) (h : i ∈ s) := mem_image_of_mem key h
  exact ⟨fun i hi => (hr.range _ (mem i hi)).2,fun i hi j hj =>
    ⟨hr.inj (mem i hi) (mem j hj),congrArg R⟩⟩

theorem Codes.trans {v : A → ℕ} {N' : ℕ} (h : Codes s tag key N)
    (h' : Codes s key v N') : Codes s tag v N' :=
  ⟨h'.bound,fun i hi j hj => (h'.exact i hi j hj).trans (h.exact i hi j hj)⟩

end Word3.Rank.Partition
