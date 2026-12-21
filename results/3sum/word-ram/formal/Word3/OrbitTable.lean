import Word3.OrbitAddress

/-! Canonical side inverses, their product, and the orbit validity test.
The row and source tables can be queried independently once the label
is fixed. The shared header is the sum of the two selected headers. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators

abbrev Values (H A B : Type*) := (H × A) × (H × B)

variable {G H A B : Type*} [Fintype G] [DecidableEq G] {k : ℕ}
variable (p : ℕ) [Fact p.Prime] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
variable [DecidableEq H] [DecidableEq A] [DecidableEq B]
variable (P : G → H) (R : G × Slot → A) (U : G × Slot → B)

def sideImage (src : Bool) (s : Layout G k) : Finset (H × A) :=
  univ.image (encode p P R src s)

def lookup (src : Bool) (s : Layout G k) (x : H × A) : Option (Word G) :=
  if x ∈ sideImage p P R src s then some (side src s (Function.invFun (encode p P R src s) x))
  else none

def rawPairs (s : Layout G k) : Finset (Values H A B) :=
  sideImage p P R false s ×ˢ sideImage p P U true s

def selected (s : Layout G k) (x : Values H A B) : Word G :=
  pack s (Function.invFun (encode p P R false s) x.1) (Function.invFun (encode p P U true s) x.2)

def payload (s : Layout G k) (w : Word G) : Values H A B :=
  (encode p P R false s w,encode p P U true s w)

theorem payload_raw (s : Layout G k) (w : Word G) :
    payload p P R U s w ∈ rawPairs p P R U s :=
  mem_product.mpr ⟨mem_image_of_mem _ (mem_univ w),mem_image_of_mem _ (mem_univ w)⟩

theorem inverse_ok (s : Layout G k) (x : Values H A B) (hx : x ∈ rawPairs p P R U s) :
    payload p P R U s (selected p P R U s x) = x := by
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  obtain ⟨a,_,ha⟩ := mem_image.mp hr
  obtain ⟨b,_,hb⟩ := mem_image.mp hu
  apply Prod.ext
  · change encode p P R false s (selected p P R U s x) = x.1
    rw [selected,encode,pack_side_row]
    exact Function.invFun_eq (f:=encode p P R false s) ⟨a,ha⟩
  · change encode p P U true s (selected p P R U s x) = x.2
    rw [selected,encode,pack_side_source]
    exact Function.invFun_eq (f:=encode p P U true s) ⟨b,hb⟩

theorem selected_inj (s : Layout G k) :
    Set.InjOn (selected p P R U s) (rawPairs p P R U s : Set (Values H A B)) := by
  intro x hx y hy he
  exact (inverse_ok p P R U s x hx).symm.trans
    ((congrArg (payload p P R U s) he).trans (inverse_ok p P R U s y hy))

theorem lookup_pair (s : Layout G k) (x : Values H A B) (hx : x ∈ rawPairs p P R U s) :
    lookup p P R false s x.1 = some (side false s (selected p P R U s x)) ∧
    lookup p P U true s x.2 = some (side true s (selected p P R U s x)) := by
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  rw [lookup,lookup,ite_eq_left hr,ite_eq_left hu,selected,pack_side_row,pack_side_source]
  exact ⟨rfl,rfl⟩

def stem (x : Values H A B) : H := x.1.1 + x.2.1

theorem selected_header (s : Layout G k) (x : Values H A B) (hx : x ∈ rawPairs p P R U s) :
    header p P (selected p P R U s x) = stem x := by
  rw [header_split p P s]
  exact congrArg stem (inverse_ok p P R U s x hx)

def admitted (C : Code G k) (cap : ℕ) (s : Layout G k) : Finset (Values H A B) :=
  (rawPairs p P R U s).filter fun x =>
    Free C (selected p P R U s x) ∧ Light p P cap (selected p P R U s x)

def valid (C : Code G k) (cap : ℕ) (s : Layout G k) (w : Word G) : Prop :=
  selected p P R U s (payload p P R U s w) = w ∧ Free C w ∧ Light p P cap w

theorem valid_iff (C : Code G k) (cap : ℕ) (s : Layout G k) (w : Word G) :
    valid p P R U C cap s w ↔ ∃ x ∈ admitted p P R U C cap s, selected p P R U s x = w := by
  constructor
  · rintro ⟨h,hf,hl⟩
    exact ⟨_,mem_filter.mpr ⟨payload_raw p P R U s w,h.symm ▸ (show Free C w ∧ Light p P cap w from
      ⟨hf,hl⟩)⟩,h⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx,hf,hl⟩ := mem_filter.mp hx
    exact ⟨by rw [inverse_ok p P R U s x hx],hf,hl⟩

theorem selected_address (C : Code G k) (cap : ℕ) (s : Layout G k)
    (x : Values H A B) (hx : x ∈ admitted p P R U C cap s) :
    let w := selected p P R U s x
    rep C w ∈ reps p P C cap (stem x) ∧
    payload p P R U s (move C (number C w) (rep C w)) = x ∧
    valid p P R U C cap s (move C (number C w) (rep C w)) := by
  obtain ⟨hx',hf,hl⟩ := mem_filter.mp hx
  dsimp only
  rw [address,← selected_header p P R U s x hx']
  exact ⟨rep_mem p hf hl,inverse_ok p P R U s x hx',
    (valid_iff p P R U C cap s _).mpr ⟨x,hx,rfl⟩⟩

theorem sideImage_lower (src : Bool) (s : Layout G k)
    (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k) (h : loss p P R src s ≤ 200) :
    2^sideBits src k ≤ 800 * (sideImage p P R src s).card := by
  have hh := many_values (many_typical src s hk hN) (f:=encode p P R src s)
    (b:=sideBits src k) h
  rw [div_le_iff₀ (by norm_num),mul_comm] at hh
  exact_mod_cast hh

theorem rawPairs_lower (s : Layout G k) (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k)
    (h : loss p P R false s + loss p P U true s ≤ 200) :
    Fintype.card (Word G) ≤ 640000 * (rawPairs p P R U s).card := by
  have h1 := sideImage_lower p P R false s hk hN ((le_add_of_nonneg_right
    (loss_nonneg p P U true s)).trans h)
  have h2 := sideImage_lower p P U true s hk hN ((le_add_of_nonneg_left
    (loss_nonneg p P R false s)).trans h)
  have he : 4 * Fintype.card G = sideBits false k + sideBits true k := by
    rw [hN]
    simp only [sideBits,Bool.false_eq_true,ite_false,ite_true]
    ring
  rw [word_card,he,pow_add,rawPairs,card_product]
  exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)

end Word3.Orbit
