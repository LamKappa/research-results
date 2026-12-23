module

public import OFT.Law
public import OFT.Witness

/-! A finite, constructive law on prefix endpoints, with the large
last gap charged exactly once. No infinite geometric input is used. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0
@[simp] theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := by simp [bit,hp]
@[simp] theorem bit_no {p : Prop} (hp : ¬ p) : bit p = 0 := by simp [bit,hp]
@[simp] theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases e : p
  · rw [bit_yes e,bit_yes (h e)]
  · rw [bit_no e];exact bit_nonneg _

/-- Positive amount equal to a nonempty prefix sum. -/
def Entry (g : Gaps) (z : ℝ) := ∃ u v : Gaps, g = u ++ v ∧ u ≠ [] ∧ z = u.sum

theorem Entry.first {a : ℝ} {g : Gaps} : Entry (a::g) a :=
  ⟨[a],g,rfl,by simp,by simp⟩

theorem Entry.shift {z : ℝ} {g : Gaps} (h : Entry g z) (a : ℝ) :
    Entry (a::g) (a+z) := by
  obtain ⟨u,v,rfl,_,rfl⟩ := h
  exact ⟨a::u,v,rfl,List.cons_ne_nil _ _, by simp⟩

theorem Entry.append {z : ℝ} {g : Gaps} (h : Entry g z) (l : Gaps) :
    Entry (g++l) z := by
  obtain ⟨u,v,rfl,k,rfl⟩ := h
  exact ⟨u,v++l,by simp,k,rfl⟩

theorem Entry.bounds {z a : ℝ} {g : Gaps} (h : Entry (a::g) z) (p : Positive (a::g)) :
    a ≤ z ∧ z ≤ (a::g).sum := by
  obtain ⟨u,v,e,k,rfl⟩ := h
  cases u with
  | nil => contradiction
  | cons b us =>
    simp only [List.cons_append,List.cons.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    have h' := (Positive.cons_iff.mp p).2
    have hn : Positive v := fun x hx => h' x (List.mem_append_right _ hx)
    rw [List.sum_cons,List.sum_cons,List.sum_append]
    constructor <;> linarith [h'.of_append.sum_nonneg,hn.sum_nonneg]

theorem Entry.pos {z : ℝ} {g : Gaps} (h : Entry g z) (p : Positive g) : 0 < z := by
  obtain ⟨u,v,rfl,k,rfl⟩ := h
  exact p.of_append.sum_pos k

theorem Entry.integer {z : ℝ} {g : Gaps} (h : Entry g z) (p : Integral g) :
    ∃ k : ℕ, z = k := by
  obtain ⟨u,v,rfl,_,rfl⟩ := h
  exact Integral.sum (g:=u) fun x hx => p x (List.mem_append_left _ hx)

structure Draw (g : Gaps) where
  α : Type
  [ft : Fintype α]
  law : Law α
  X : α → ℝ
  last : α
  hits : ∀ a, Entry g (X a)
  final : X last = g.sum
  atom : 0 < law.w last

attribute [instance] Draw.ft

namespace Draw
variable {g : Gaps}

def Residual (P : Draw g) (H ξ : ℝ) :=
  ∀ x : ℝ, 0 ≤ x →
    P.law.E (fun a => max (P.X a - x) 0) ≤
    H * P.law.E (fun a => bit (x < P.X a)) + P.law.w P.last * ξ

def terminal (d : ℝ) : Draw [d] where
  α := Unit
  law := Law.unit
  X _ := d
  last := ()
  hits _ := Entry.first
  final := by simp
  atom := by simp [Law.unit]

def prepend (P : Draw g) (d q : ℝ) (hq : 0 < q) (h1 : q < 1) : Draw (d::g) where
  α := Option P.α
  law := P.law.mix q hq.le h1.le
  X v := Option.elim v d (fun a => d+P.X a)
  last := some P.last
  hits := by
    rintro (_|a)
    · exact Entry.first
    · exact (P.hits a).shift d
  final := by simp [Option.elim,P.final]
  atom := mul_pos hq P.atom

theorem residual_terminal {d D H : ℝ} (hD : D ≤ H) :
    (terminal d).Residual H (max (d-D) 0) := by
  intro x hx
  change Law.unit.E (fun _ => max (d - x) 0) ≤
    H * Law.unit.E (fun _ => bit (x < d)) + 1 * max (d-D) 0
  rw [Law.unit_E,Law.unit_E,one_mul]
  by_cases h : x < d
  · rw [bit_yes h,max_eq_left (by linarith : 0 ≤ d-x)]
    linarith [le_max_left (d-D) 0]
  · rw [bit_no h,max_eq_right (by linarith : d-x ≤ 0),mul_zero,zero_add]
    exact le_max_right _ _

theorem residual_prepend {d D H ξ q : ℝ} (P : Draw g) (pg : Positive g)
    (h : P.Residual H ξ) (hd : d ≤ D) (hq : 0 < q) (h1 : q < 1)
    (hH : D+q*H ≤ H) :
    (P.prepend d q hq h1).Residual H ξ := by
  intro x hx
  let Q := P.law.mix q hq.le h1.le
  let Z := fun v : Option P.α => Option.elim v d (fun a => d+P.X a)
  change Q.E (fun v => max (Z v - x) 0) ≤
    H * Q.E (fun v => bit (x < Z v)) + q * P.law.w P.last * ξ
  unfold Q Z
  rw [Law.mix_E,Law.mix_E]
  simp only [Option.elim]
  by_cases hdx : x < d
  · have hs (a : P.α) := (P.hits a).pos pg
    have he : P.law.E (fun a => max (d+P.X a-x) 0) =
        (d-x) + P.law.E P.X := by
      conv => rhs; lhs; rw [← P.law.const (d-x)]
      rw [←Law.add]
      exact P.law.congr fun a => by rw [max_eq_left (by linarith [hs a] : 0 ≤ d+P.X a-x)];ring
    have hi : P.law.E (fun a => bit (x < d+P.X a)) = 1 :=
      (P.law.congr (g:=fun _ => 1) fun a => bit_yes (by linarith [hs a])).trans (P.law.const 1)
    have hi0 : P.law.E P.X ≤ H+P.law.w P.last*ξ := by
      simpa [fun a => bit_yes (hs a),fun a => max_eq_left (hs a).le] using h 0 le_rfl
    rw [he,hi,bit_yes hdx,max_eq_left (by linarith : 0 ≤ d-x)]
    linarith [mul_le_mul_of_nonneg_left hi0 hq.le]
  · have hh := h (x-d) (by linarith)
    rw [bit_no hdx,max_eq_right (by linarith : d-x ≤ 0)]
    have he (a : P.α) : d+P.X a-x = P.X a-(x-d) := by ring
    have hi (a : P.α) : x < d+P.X a ↔ x-d < P.X a := by constructor <;> intro h' <;> linarith
    simp only [he,hi]
    linarith [mul_le_mul_of_nonneg_left hh hq.le]

/-- The finite-support geometric construction for equation (11), at any clipping D. -/
theorem geometric {d D H q : ℝ} (u : Gaps)
    (hu : Positive u) (hd : 0 < d) (hD : MaxGap u ≤ D)
    (hq : 0 < q) (h1 : q < 1) (hH : D+q*H ≤ H) (hDH : D ≤ H) :
    ∃ P : Draw (u ++ [d]), P.Residual H (max (d-D) 0) := by
  induction u with
  | nil => exact ⟨terminal d, residual_terminal hDH⟩
  | cons a u ih =>
    obtain ⟨ha,hpu⟩ := Positive.cons_iff.mp hu
    obtain ⟨haD,huD⟩ := max_le_iff.mp hD
    obtain ⟨P,h⟩ := ih hpu huD
    have pg : Positive (u ++ [d]) := by
      intro x hx
      rcases List.mem_append.mp hx with h'|h'
      · exact hpu _ h'
      · simp only [List.mem_singleton] at h';rwa [h']
    exact ⟨P.prepend a q hq h1, residual_prepend P pg h haD hq h1 hH⟩

end Draw
end OFT
