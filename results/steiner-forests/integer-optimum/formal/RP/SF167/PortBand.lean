import RP.SF167.PortShortest
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}

variable {K₀ : Type} {d : Device V I K₀} {l : List K₀}

structure Book (g : Net V E D) (a : I → Pouch D) (L S : Finset I) (u : I → ℚ)
    (h b t : ℚ) (m : ℕ) (d : Device V I K₀) : Prop where
  lower : 0 ≤ h
  pos : 0 ≤ b
  diff : h ≤ 2*b
  tax : 0 ≤ t
  width : 2*b ≤ (m:ℚ)*t
  localKey : ∀ j, (d.info j).keys ⊆ S
  minimum : ∀ j, (d.info j).keys.Nonempty → t ≤ (d.info j).price
  action : ∀ H j, Arc g a H L u h b (d.src j) (d.dst j) (d.info j).keys (d.info j).price

namespace Book
variable (r : Book g a L S u h b t m d)
include r

theorem path (H : Finset V) (he : Path d x y l) :
    Tape g a H L u h b x y (l.map d.info) := by
  induction he with
  | stay => exact .nil _
  | leg he _ ih =>
    subst_vars
    exact .push (r.action H _) ih

theorem keys (l : List K₀) : allKeys (l.map d.info) ⊆ S := by
  induction l with
  | nil => simp [allKeys]
  | cons j l ih =>
    rw [List.map_cons,allKeys]
    exact union_subset (r.localKey j) ih

theorem priced (l : List K₀) : Surcharge t (l.map d.info) := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨(r.action ∅ j).nn,r.minimum j⟩

variable [Fintype K₀]

theorem charged {w : Memory K₀ m} (hs : l ∈ d.routes m n x y w) (H : Finset V) :
    Deliver g a H u (L ∪ S) x y (d.fee l) (4*b) :=
  window_delivery (r.path H (Device.correct hs).1) (Device.correct hs).2.1.window
    (r.priced l) r.pos r.lower r.diff r.tax r.width le_rfl (r.keys l)

omit [Fintype K₀] in
theorem cost_nn (l : List K₀) : 0 ≤ d.fee l :=
  (mul_nonneg (Nat.cast_nonneg _) r.tax).trans (r.priced l).cost

/-- A comparison route is admitted for its actual nominal price. The
minimum at this same entry has a prefix-robust physical readback. -/
theorem bridge (hp : Path d x y l)
    (hd : (l.map d.info).Pairwise fun a b => Disjoint a.keys b.keys) (hl : l.length ≤ n) :
    ∃ l' ∈ d.routes m n x y (fun _ => none), 0 ≤ d.fee l' ∧ d.fee l' ≤ d.fee l ∧
      ∀ H, Deliver g a H u (L ∪ S) x y (d.fee l') (4*b) := by
  obtain ⟨l',he,hb⟩ := Device.any_clean m hp hd hl
  exact ⟨l',he,r.cost_nn _,hb,r.charged he⟩

end Book

end
end R67.Parcel
