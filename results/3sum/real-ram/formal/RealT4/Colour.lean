import RealT4.Vegas

/-!
Two bit positions suffice to give different roles to three distinct input
positions. Repeated values have separate labels. The last list is negated.
-/
namespace RealT4.Colour
open RealT4.Board RealT4.Ordered RealT4.Sep

abbrev Roles := ℕ × ℕ × ℕ
abbrev Paint := Pt × Roles
def distinct (r : Roles) := r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2
instance (r : Roles) : Decidable (distinct r) :=
  inferInstanceAs (Decidable (r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2))

def palette : List Roles :=
  (List.range 4 ×ˢ (List.range 4 ×ˢ List.range 4)).filter (fun t => decide (distinct t))

def paints (h : ℕ) := square h ×ˢ palette
def bit (i j : ℕ) := high i j % 2
def colour (m : Pt) (i : ℕ) := bit i m.1*2+bit i m.2

theorem paint_size (h : ℕ) : (paints h).length=h*h*24 := by
  rw [paints,List.length_product, square_len]
  have : palette.length=24 := by decide
  rw [this]

theorem paint_mem {h : ℕ} {t : Paint} : t ∈ paints h ↔
    fine h t.1 ∧ (t.2.1 < 4 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 4) ∧ distinct t.2 := by
  rcases t with ⟨p,a,b,c⟩
  simp [paints,palette,List.mem_product,List.mem_filter,square_mem,and_assoc]

theorem bit_small (i t : ℕ) : bit i t < 2 := Nat.mod_lt _ (by decide)
theorem colour_small (m : Pt) (i : ℕ) : colour m i < 4 := by
  have := bit_small i m.1
  have := bit_small i m.2
  unfold colour;omega

theorem bit_witness {h i j : ℕ} (hi : i<2^h) (hj : j<2^h) (hn : i≠j) :
    ∃ t < h, bit i t ≠ bit j t := by
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · obtain ⟨t,ht,hc⟩ := cut_exists hlt hj
    exact ⟨_,ht,fun he => hc.2.2 (he.symm.trans (show bit i t=0 from hc.2.1))⟩
  · obtain ⟨t,ht,hc⟩ := cut_exists hgt hi
    exact ⟨_,ht,fun he => hc.2.2 (he.trans (show bit j t=0 from hc.2.1))⟩

theorem colours_neq {i j s t : ℕ} (d : bit i s ≠ bit j s ∨ bit i t ≠ bit j t) :
    colour (s,t) i ≠ colour (s,t) j := by
  intro h
  obtain ⟨h₁,h₂⟩ := (radix (bit_small i t) (bit_small j t)).mp h
  exact d.elim (fun e => e h₁) (fun e => e h₂)

theorem separating {h i j k : ℕ} (hi : i<2^h) (hj : j<2^h) (hk : k<2^h)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ t ∈ paints h, colour t.1 i=t.2.1 ∧ colour t.1 j=t.2.2.1 ∧ colour t.1 k=t.2.2.2 := by
  obtain ⟨s,hs,h₀⟩ := bit_witness hi hj hij
  have h₁ : ∃ t < h, (bit i s≠bit k s ∨ bit i t≠bit k t) ∧
      (bit j s≠bit k s ∨ bit j t≠bit k t) := by
    by_cases e : bit i s=bit k s
    · obtain ⟨t,ht,he⟩ := bit_witness hi hk hik
      exact ⟨_,ht,Or.inr he,Or.inl (fun hx => h₀ (e.trans hx.symm))⟩
    · obtain ⟨t,ht,he⟩ := bit_witness hj hk hjk
      exact ⟨_,ht,Or.inl e,Or.inr he⟩
  obtain ⟨t,ht,ha,hb⟩ := h₁
  let m := (s,t)
  exact ⟨(m,colour m i,colour m j,colour m k),paint_mem.mpr
     ⟨⟨hs,ht⟩,⟨colour_small _ _,colour_small _ _,colour_small _ _⟩,colours_neq (Or.inl h₀),
       colours_neq ha,colours_neq hb⟩,rfl,rfl,rfl⟩

def group (t : Paint) (a : ℕ) (xs : Block) :=
  xs.filter (fun x => decide (colour t.1 x.2=a))
def flip (x : Item) : Item := (-x.1,x.2)
def split (xs : Block) (t : Paint) : Instance :=
  (group t t.2.1 xs,group t t.2.2.1 xs,(group t t.2.2.2 xs).map flip)

theorem fits_group {n : ℕ} {xs} (h : fits n xs) (t : Paint) (a : ℕ) :
    fits n (group t a xs) :=
  ⟨(List.length_filter_le _ _).trans h.1,fun _ hi => h.2 _ (List.mem_filter.mp hi).1⟩

theorem fits_split {n : ℕ} {xs} (h : fits n xs) (t : Paint) :
    Fits n (split xs t) := by
  have hf := fits_group h t t.2.2.2
  refine ⟨fits_group h t _,fits_group h t _,(List.length_map _).le.trans hf.1,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact hf.2 a ha

end RealT4.Colour
