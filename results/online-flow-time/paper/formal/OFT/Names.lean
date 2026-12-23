module

public import OFT.Interior

/-! Job IDs live in one countably infinite space. Only the finite
set of currently visible IDs is exposed. Pulling a rule back to an
arbitrary finite carrier is a change of coordinates. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι κ : Type} {f : ι ↪ ℕ} {g : κ ↪ ℕ} {b : Board ι} {d : Board κ}
  {n : ℕ} {i : ι} {j : κ} {R : Rule ℕ}

def defaultNames (ι : Type) [Fintype ι] : ι ↪ ℕ :=
  (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding

def nameValue {α : Type} (S : Finset ι) (f : ι ↪ ℕ) (v : ι → α) (z : α) (n : ℕ) :=
  if h : n ∈ S.map f then v (mem_map.mp h).choose else z

theorem name_eq {α : Type} {S : Finset ι} (f : ι ↪ ℕ) {v : ι → α} {z : α} (hi : i ∈ S) :
    nameValue S f v z (f i) = v i := by
  have h := (mem_map' f).mpr hi
  rw [nameValue,dite_eq_left h]
  exact congrArg v (f.injective (mem_map.mp h).choose_spec.2)

def Board.named (b : Board ι) (f : ι ↪ ℕ) : Board ℕ :=
  ⟨b.live.map f,nameValue b.live f b.op default,
    nameValue b.live f b.x 0,nameValue b.live f b.r 0⟩

theorem Board.name_op (f : ι ↪ ℕ) (hi : i ∈ b.live) : (b.named f).op (f i) = b.op i :=
  name_eq _ hi
theorem Board.name_x (f : ι ↪ ℕ) (hi : i ∈ b.live) : (b.named f).x (f i) = b.x i :=
  name_eq _ hi
theorem Board.name_r (f : ι ↪ ℕ) (hi : i ∈ b.live) : (b.named f).r (f i) = b.r i :=
  name_eq _ hi
@[simp] theorem Board.name_live (b : Board ι) (f : ι ↪ ℕ) : (b.named f).live = b.live.map f := rfl

theorem nameValue_eq {α : Type} {v : ι → α} {w : κ → α} (z : α)
    {S : Finset ι} {T : Finset κ} (hm : S.map f = T.map g)
    (he : ∀ i ∈ S, ∀ j ∈ T, f i = g j → v i = w j) :
    nameValue S f v z = nameValue T g w z := by
  funext n
  by_cases hn : n ∈ S.map f
  · have hn' := hm ▸ hn
    obtain ⟨i,hi,ei⟩ := mem_map.mp hn
    obtain ⟨j,hj,ej⟩ := mem_map.mp hn'
    rw [←ei,name_eq _ hi,ei,←ej,name_eq _ hj]
    exact he i hi j hj (ei.trans ej.symm)
  · have hn' : n ∉ T.map g := by rwa [←hm]
    simp only [nameValue,dite_eq_right hn,dite_eq_right hn']

theorem Board.named_eq (hm : b.live.map f = d.live.map g)
    (he : ∀ i ∈ b.live, ∀ j ∈ d.live, f i = g j →
      b.op i = d.op j ∧ b.x i = d.x j ∧ b.r i = d.r j) :
    b.named f = d.named g := by
  unfold named
  exact Board.mk.injEq .. |>.mpr ⟨hm,nameValue_eq _ hm (fun i hi j hj h => (he i hi j hj h).1),
    nameValue_eq _ hm (fun i hi j hj h => (he i hi j hj h).2.1),
    nameValue_eq _ hm (fun i hi j hj h => (he i hi j hj h).2.2)⟩

def back (f : ι ↪ ℕ) (n : ℕ) : Option ι :=
  if h : ∃ i, f i = n then some h.choose else none

@[simp] theorem back_name (f : ι ↪ ℕ) (i : ι) : back f (f i) = some i := by
  have he : ∃ z, f z = f i := ⟨_,rfl⟩
  rw [back,dite_eq_left he,f.injective he.choose_spec]

def pull (R : Rule ℕ) (f : ι ↪ ℕ) : Rule ι :=
  fun b => (R (b.named f)).bind (back f)

theorem pull_eq (hr : R.Sound) (b : Board ι) (f : ι ↪ ℕ) :
    (pull R f b).map f = R (b.named f) := by
  unfold pull
  cases he : R (b.named f) with
  | none => rfl
  | some n =>
    obtain ⟨i,_,rfl⟩ := mem_map.mp ((hr _).2 n he)
    simp

theorem pull_sound (hr : R.Sound) (f : ι ↪ ℕ) : (pull R f).Sound := by
  intro b
  constructor
  · intro he
    have h := pull_eq hr b f
    rw [he,Option.map_none] at h
    exact map_injective f (by simpa only [Board.name_live,map_empty] using (hr _).1 h.symm)
  · intro i he
    have h := pull_eq hr b f
    rw [he,Option.map_some] at h
    exact (mem_map' f).mp ((hr _).2 (f i) h.symm)

theorem pull_inc (hr : R.Sound) (he : b.named f = d.named g) (hi : f i = g j) (δ : ℝ) :
    inc (pull R f b) δ i = inc (pull R g d) δ j := by
  have h : pull R f b = some i ↔ pull R g d = some j := by
    rw [←(Option.map_injective f.injective).eq_iff,←(Option.map_injective g.injective).eq_iff,
      pull_eq hr,pull_eq hr,Option.map_some,Option.map_some,he,hi]
  unfold inc
  exact if_congr h rfl rfl

end OFT
