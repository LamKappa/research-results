import DD.Budget.Extend
/-!
Height accounting: exact values on step functions, via finite positive
quadratures. The endpoint convention is (0,u]. No background measure or
interchange theorem is assumed.
-/
namespace DD.Budget
noncomputable section
open Finset

def upto (a t : ℝ) : ℝ := if t ≤ a then 1 else 0
def height (t : ℝ) := 0 < t

structure Sample where
  run : (ℝ → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ f g, (∀ t, 0 < t → f t ≤ g t) → run f ≤ run g

namespace Sample
def prices (s : Sample) (J : Finset ℝ) :=
  ∀ a ∈ J, s.run (upto a) = max 0 a

def localOn (s : Sample) (b : ℝ) :=
  ∀ f g, (∀ t, 0 < t → t ≤ b → f t = g t) → s.run f = s.run g

def zero : Sample := ⟨0,fun _ _ _ => le_rfl⟩

def extend (s : Sample) {a b : ℝ} (hb : 0 ≤ b) (ha : b < a) : Sample where
  run :=
    { toFun := fun f => s.run f+(a-b)*f a
      map_add' := by intro f g;rw [map_add,Pi.add_apply];ring
      map_smul' := by intro c f;rw [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
        smul_eq_mul,smul_eq_mul];ring }
  mono := fun _ _ h => add_le_add (s.mono _ _ h)
    (mul_le_mul_of_nonneg_left (h _ (hb.trans_lt ha)) (sub_nonneg.mpr ha.le))

theorem extend_eq (s : Sample) {a b : ℝ} (hb : 0 ≤ b) (ha : b < a) (f : ℝ → ℝ) :
    (s.extend hb ha).run f = s.run f + (a-b)*f a := rfl

theorem build (J : Finset ℝ) :
    ∃ (s : Sample) (b : ℝ), 0 ≤ b ∧ (∀ z ∈ J, z ≤ b) ∧ s.prices J ∧ s.localOn b ∧
      s.run (fun _ => 1) = b ∧ (0 < b → b ∈ J) := by
  induction J using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with e|ne
    · subst H
      refine ⟨zero,0,le_rfl,by simp,by simp [prices],fun _ _ _ => rfl,rfl,?_⟩
      simp
    let a := H.max' ne
    have ha : a ∈ H := max'_mem _ _
    have hi (t) (ht : t ∈ H) : t ≤ a := le_max' _ _ ht
    by_cases pos : 0 < a
    · obtain ⟨s,b,hb,big,price,same,sum,attain⟩ := ih (H.erase a) (erase_ssubset ha)
      have lt (v) (hv : v ∈ H.erase a) : v < a :=
        lt_of_le_of_ne (hi _ (mem_erase.mp hv).2) (mem_erase.mp hv).1
      have ba : b < a := by
        rcases hb.eq_or_lt with e|h
        · exact e ▸ pos
        · exact lt b (attain h)
      refine ⟨s.extend hb ba,a,pos.le,hi,?_,?_,?_,fun _ => ha⟩
      · intro t ht
        rw [extend_eq]
        by_cases e : t=a
        · subst t
          have val : s.run (upto a) = b := by
            refine (same _ _ ?_).trans sum
            exact fun r _ h => ite_eq_left (h.trans ba.le)
          rw [val,upto,ite_eq_left le_rfl,max_eq_right pos.le];ring
        · have p := mem_erase.mpr ⟨e,ht⟩
          rw [price _ p,upto,ite_eq_right (lt _ p).not_ge,mul_zero,add_zero]
      · intro f g e
        rw [extend_eq,extend_eq,same f g (fun t u v => e _ u (v.trans ba.le)),e a pos le_rfl]
      · rw [extend_eq,sum];ring
    · have b := le_of_not_gt pos
      refine ⟨zero,0,le_rfl,(fun t ht => (hi t ht).trans b),?_,fun _ _ _ => rfl,rfl,?_⟩
      · exact fun t ht => (max_eq_left ((hi t ht).trans b)).symm
      · simp
end Sample

def Step (f : ℝ → ℝ) (z : ℝ) :=
  ∃ J : Finset ℝ, ∀ m : Sample, m.prices J → m.run f = z

namespace Step
variable {f g : ℝ → ℝ} {u v : ℝ}

theorem zero : Step 0 0 := ⟨∅,fun m _ => map_zero m.run⟩
theorem add (h : Step f u) (k : Step g v) : Step (f+g) (u+v) := by
  obtain ⟨J,h⟩ := h;obtain ⟨K,k⟩ := k
  refine ⟨J∪K,fun m ok => ?_⟩
  rw [map_add,h _ (fun a ha => ok a (mem_union_left _ ha)),
    k _ (fun a ha => ok a (mem_union_right _ ha))]

theorem scale (r : ℝ) (h : Step f u) : Step (r • f) (r*u) := by
  obtain ⟨J,h⟩ := h
  exact ⟨J,fun m ok => by rw [map_smul,h m ok,smul_eq_mul]⟩

theorem le (h : Step f u) (k : Step g v) (q : ∀ t, height t → f t ≤ g t) : u ≤ v := by
  obtain ⟨J,h⟩ := h;obtain ⟨K,k⟩ := k
  obtain ⟨m,b,_,_,ok,_⟩ := Sample.build (J∪K)
  rw [←h m (fun a ha => ok a (mem_union_left _ ha)),
      ←k m (fun a ha => ok a (mem_union_right _ ha))]
  exact m.mono _ _ q

theorem length (u : ℝ) : Step (upto u) (max 0 u) :=
  ⟨{u},fun _ h => h _ (mem_singleton_self _)⟩

theorem rules : Rules height Step :=
  ⟨zero,fun h k => h.add k,fun c {_ _} h => h.scale c,fun h k e => h.le k e⟩
end Step

def spatial := Classical.choice Step.rules.extension
def width := spatial.pay
theorem length (u : ℝ) : width (upto u) = max 0 u := spatial.agrees (Step.length u)
end
end DD.Budget
