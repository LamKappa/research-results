import RP.SF85.PortLevel
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band
variable {r : ℕ} {tax : I → ℚ}


def Access (g : Net V E D) (q : V → V → ℚ) (h : ℚ) (x y : V) (c : ℚ) :=
  g.walk univ x y ∧ (Link g x y c ∨ q x y ≤ c + h)

omit [Fintype V] [DecidableEq V] in
theorem Access.direct (q : V → V → ℚ) (h : ℚ) (he : Link g x y c) :
    Access g q h x y c := ⟨he.reachable,.inl he⟩

theorem Access.bound (hh : 0 ≤ h) (he : Access g q h x y c) :
    jointPrice g q h x y ≤ c + 2*h := by
  rcases he.2 with h1|h2
  · exact (min_le_left _ _).trans ((direct_le h1).trans (by linarith only [hh]))
  exact (min_le_right _ _).trans (by linarith only [h2])

/-- Ordinary true paths carry no child toll. A decorated gap is charged
once, after choosing a lower connector that dominates its net cost. -/
inductive Design (g : Net V E D) (q : V → V → ℚ) (h : ℚ) :
    Finset V → Finset V → ℕ → ℕ → ℚ → Prop
  | stop {X : Finset V} : Design g q h X X 0 0 0
  | direct {X R : Finset V} {x y : V} {n m : ℕ} {c t : ℚ} (hx : x ∈ X)
      (route : Link g x y c) (tail : Design g q h (insert y X) R n m t) :
      Design g q h X R (n+1) m (c+t)
  | lower {X R : Finset V} {x y : V} {n m : ℕ} {c t : ℚ} (hx : x ∈ X)
      (route : g.walk univ x y) (dominates : q x y ≤ c+h)
      (tail : Design g q h (insert y X) R n m t) :
      Design g q h X R (n+1) (m+1) (c+t)

theorem Design.mesh (hd : Design g q h X Y n m c) :
    ∃ w ≤ c+2*h*(m:ℚ), Mesh g univ (jointPrice g q h) X Y n w := by
  induction hd with
  | stop => exact ⟨0,by simp,.stop⟩
  | direct hx hw _ ih =>
    obtain ⟨w,hb,h1⟩ := ih
    refine ⟨_,?_,.arc hx hw.reachable h1⟩
    unfold jointPrice
    rw [add_assoc]
    exact add_le_add ((min_le_left _ _).trans (direct_le hw)) hb
  | lower hx hw he _ ih =>
    obtain ⟨w,hb,h1⟩ := ih
    refine ⟨_,?_,.arc hx hw h1⟩
    unfold jointPrice
    apply le_trans (add_le_add (min_le_right _ _) le_rfl)
    push_cast
    linarith only [he,hb]

def tagCost (u tax : I → ℚ) (T : Finset I) := -(∑ i ∈ T, u i) + 2 * ∑ i ∈ T, tax i

structure Small (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q : V → V → ℚ) (h b : ℚ) (r n : ℕ) (x y : V) (T : Finset I) (c : ℚ) : Prop where
  sub : T ⊆ S
  nonempty : T.Nonempty
  size : T.card ≤ r
  close : room g a b x y T
  assemble : ∃ X, y ∈ X ∧ witnessed g a T X ∧ ∃ j ≤ n, ∃ m,
      m + 1 ≤ 2*T.card ∧ Design g q h {x} X j m c

theorem Small.leg (hs : Small g a S q h b r n x y T c)
    (hh : 0 ≤ h) (hpay : ∀ i ∈ S, 4*h ≤ tax i) :
    ∃ v : ↥(pieces g a S q h b r n),
      v.val.1 = x ∧ v.val.2.1 = y ∧ v.val.2.2.1 = T ∧
        ((device (pieces g a S q h b r n) u tax).info v).price + 2*h ≤ c + tagCost u tax T := by
  obtain ⟨X,hy,hw,j,hj,m,hm,hdesign⟩ := hs.assemble
  obtain ⟨z,hz,hmesh⟩ := hdesign.mesh
  have hwire : Wire g univ (jointPrice g q h) x (insert y X) n z :=
    ⟨X,insert_subset hy (Subset.refl _),j,hj,z,le_rfl,hmesh⟩
  obtain ⟨t,ht,he⟩ := offer_of_wire hs.sub hs.size hw hs.close hwire
  have hsum := sum_le_sum (s:=T) (fun i hi => hpay _ (hs.sub hi))
  rw [sum_const,nsmul_eq_mul] at hsum
  have hmc : (m:ℚ)+1 ≤ 2*(T.card:ℚ) := by exact_mod_cast hm
  refine ⟨⟨(x,y,T,t),he⟩,rfl,rfl,rfl,?_⟩
  dsimp only [device,tagCost]
  linarith only [ht,hz,hsum,mul_le_mul_of_nonneg_right hmc hh]

end
end R85.Parcel

