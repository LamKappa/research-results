import Word3.OrbitImages

/-!
Free orbits and their fixed addresses. Choices are functions on finite
tables, used here only to show existence. The address equations and
injectivity below are independent of how equal orbits are represented.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators

variable {G H : Type*} [Fintype G] {k : ℕ}

def orbit (R : Code G k) (w : Word G) : Finset (Word G) :=
  univ.image fun y : ShiftBits k => move R y w

def rep (R : Code G k) (w : Word G) : Word G :=
  Function.invFun (orbit R) (orbit R w)

theorem orbit_rep (R : Code G k) (w : Word G) : orbit R (rep R w) = orbit R w :=
  Function.invFun_eq ⟨w,rfl⟩

theorem mem_orbit (R : Code G k) (w : Word G) : w ∈ orbit R w :=
  mem_image.mpr ⟨0,mem_univ _,move_zero R w⟩

theorem orbit_move (R : Code G k) (y : ShiftBits k) (w : Word G) :
    orbit R (move R y w) = orbit R w := by
  ext v
  simp only [orbit, mem_image, mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z+y,move_add R z y w⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z-y,by rw [←move_add,sub_add_cancel]⟩

theorem rep_move (R : Code G k) (y : ShiftBits k) (w : Word G) :
    rep R (move R y w) = rep R w := by
  unfold rep
  rw [orbit_move]

theorem rep_idem (R : Code G k) (w : Word G) : rep R (rep R w) = rep R w := by
  exact congrArg (Function.invFun (orbit R)) (orbit_rep R w)

def number (R : Code G k) (w : Word G) : ShiftBits k :=
  Function.invFun (fun y => move R y (rep R w)) w

theorem address (R : Code G k) (w : Word G) :
    move R (number R w) (rep R w) = w := by
  have hw : w ∈ orbit R (rep R w) := by rw [orbit_rep]; exact mem_orbit R w
  obtain ⟨y,_,hy⟩ := mem_image.mp hw
  exact Function.invFun_eq (f:=fun y => move R y (rep R w)) ⟨y,hy⟩

theorem Free.rep_free {R : Code G k} {w : Word G} (hf : Free R w) : Free R (rep R w) := by
  have h := mem_orbit R (rep R w)
  rw [orbit_rep] at h
  obtain ⟨y,_,hy⟩ := mem_image.mp h
  exact hy ▸ hf.translated y

theorem Free.number_unique {R : Code G k} {w : Word G} (hf : Free R w) (y : ShiftBits k)
    (hy : move R y (rep R w) = w) : y = number R w :=
  hf.rep_free.inj (hy.trans (address R w).symm)

theorem Free.address_move {R : Code G k} {w : Word G} (hf : Free R w) (y : ShiftBits k) :
    number R (move R y w) = number R w + y := by
  symm
  apply (hf.translated y).number_unique
  rw [rep_move,add_comm,move_add,address]

theorem address_shift {R : Code G k} {w v : Word G} (y : ShiftBits k)
    (hr : rep R v = rep R w) (hn : number R v = number R w + y) :
    v = move R y w := by
  have hh := address R v
  rw [hr,hn,add_comm,move_add,address] at hh
  exact hh.symm

variable [DecidableEq G]

theorem word_card : Fintype.card (Word G) = 2 ^ (4 * Fintype.card G) := by
  rw [Fintype.card_fun,nibble_card,pow_mul]
  rfl

theorem free_bound (D : Design G k) (hd : GoodDesign D) :
    5120000 * (univ.filter (fun w : Word G => ¬Free D.1 w)).card ≤ Fintype.card (Word G) := by
  have h := hd.1
  unfold nonfree at h
  rw [avg_flag, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num),
    one_mul,mul_comm] at h
  exact_mod_cast h

variable (p : ℕ) [Fact p.Prime] [AddCommGroup H] [Module (ZMod p) H] [DecidableEq H]

def fiber (P : G → H) (a : H) :=
  univ.filter (fun w : Word G => header p P w = a)

def Light (P : G → H) (cap : ℕ) (w : Word G) : Prop :=
  (fiber p P (header p P w)).card ≤ cap

def reps (P : G → H) (R : Code G k) (cap : ℕ) (a : H) : Finset (Word G) :=
  (fiber p P a).filter (fun w => Free R w ∧ rep R w = w ∧ Light p P cap w)

omit [DecidableEq H] [DecidableEq G] in
theorem header_rep (P : G → H) (R : Code G k) (w : Word G) :
    header p P (rep R w) = header p P w := by
  have hh := header_move p P R (number R w) (rep R w)
  rw [address] at hh
  exact hh.symm

theorem rep_mem {P : G → H} {R : Code G k} {cap : ℕ} {w : Word G}
    (hf : Free R w) (hl : Light p P cap w) :
    rep R w ∈ reps p P R cap (header p P w) := by
  rw [reps,mem_filter,fiber,mem_filter]
  refine ⟨⟨mem_univ _,header_rep p P R w⟩,hf.rep_free,rep_idem R w,?_⟩
  unfold Light
  rw [header_rep]
  exact hl

theorem rep_cap (P : G → H) (R : Code G k) (cap : ℕ) (a : H) :
    (reps p P R cap a).card * 2 ^ (130560*k) ≤ cap := by
  by_cases h : (fiber p P a).card ≤ cap
  · let V := reps p P R cap a
    have ok (w : V) : header p P w.val = a ∧ Free R w.val ∧ rep R w.val = w.val := by
      obtain ⟨hw,hf,hr,_⟩ := mem_filter.mp w.property
      exact ⟨(mem_filter.mp hw).2,hf,hr⟩
    let f : V × ShiftBits k → ↥(fiber p P a) := fun wy =>
      ⟨move R wy.2 wy.1.val,mem_filter.mpr ⟨mem_univ _,(header_move p P R _ _).trans (ok wy.1).1⟩⟩
    have hi : Function.Injective f := by
      rintro ⟨w,y⟩ ⟨v,z⟩ he
      have hm : move R y w.val = move R z v.val := congrArg Subtype.val he
      have hw := congrArg (rep R) hm
      rw [rep_move,rep_move,(ok w).2.2,(ok v).2.2] at hw
      have hv := Subtype.ext hw
      subst v
      exact Prod.ext rfl ((ok w).2.1.inj hm)
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,binary_card] at hc
    exact hc.trans h
  · have he : reps p P R cap a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw,_,_,hl⟩ := mem_filter.mp hw
      unfold Light at hl
      rw [(mem_filter.mp hw).2] at hl
      exact h hl
    simp [he]

end Word3.Orbit
