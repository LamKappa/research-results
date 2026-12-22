import RP.SF167.BandWire
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


def reduced (p : V → ℚ) (R : Finset V) (c : ℚ) := c - (1-3*Δ)*value p R
theorem split_reduced (p : V → ℚ) (R S : Finset V) (c : ℚ) :
    reduced p R c = reduced p (R ∩ S) c + reduced p (R \ S) 0 := by
  have h1 : Disjoint (R ∩ S) (R \ S) :=
    disjoint_left.mpr (fun _ hx hh => (mem_sdiff.mp hh).2 (mem_inter.mp hx).2)
  have h2 := value_sum h1 p
  rw [show R ∩ S ∪ R \ S = R by ext; simp; tauto] at h2
  unfold reduced
  rw [h2]; ring

theorem reduced_union (h : Disjoint S T) (p : V → ℚ) (a b : ℚ) :
    reduced p (S ∪ T) (a+b) = reduced p S a + reduced p T b := by
  unfold reduced
  rw [value_sum h]
  ring

def Table.Covers (d : Table g N p L) :=
  ∀ x y R c, R ⊆ L → g.rooted N x (insert y R) c → d.toll x y ≤ reduced p R c

omit [DecidableEq V] in
theorem rooted_reach (h : g.rooted N x S c) (hy : y ∈ S) : g.walk N x y := by
  obtain ⟨F,hf,_,ho⟩ := h
  exact g.lift_walk (ho _ hy) hf

/-- A stem keeps one lower-band piece undecided. It can still be extended
through as many degree-two vertices or unmarked branches as necessary. -/
def Stem (g : Net V E D) (N : Finset E) (q : V → V → ℚ) (p : V → ℚ)
    (L : Finset V) (b : ℚ) (x : V) (H : Finset V) (u : ℚ) :=
  ∃ y R, R ⊆ L ∧ ∃ c, g.rooted N x (insert y R) c ∧
    ∃ n : ℕ, n+2 ≤ 2*H.card ∧ ∃ t, Wire g N q y H n t ∧
      reduced p R c + t ≤ u + (n:ℚ)*margin b

theorem Stem.close (hc : d.Covers) (h : Stem g N (d.arc b) p L b x H u) :
    ∃ n : ℕ, n+1 ≤ 2*H.card ∧ Wire g N (d.arc b) x H n (u + (n:ℚ)*margin b) := by
  obtain ⟨y,R,hr,c,h1,n,hn,t,h2,h3⟩ := h
  have hw := (Wire.single (q:=d.arc b) (rooted_reach h1 (mem_insert_self _ _))).splice
    h2 (mem_singleton_self _)
  refine ⟨1+n,by omega,hw.relax subset_union_right le_rfl ?_⟩
  unfold Table.arc
  push_cast
  linarith only [h3,hc _ _ _ _ hr h1]

theorem Stem.carry (he : g.StepEdge N i y x) (h : Stem g N q p L b x H u) :
    Stem g N q p L b y H (g.cost i + u) := by
  obtain ⟨z,R,hr,c,h1,n,hn,t,h2,h3⟩ := h
  exact ⟨z,R,hr,_,rooted.via he h1,n,hn,t,h2,by unfold reduced at h3 ⊢; linarith only [h3]⟩

theorem Stem.addLow (h : Stem g N q p L b x H u)
    (hr : g.rooted N x R c) (hdis : Disjoint R L) :
    Stem g N q p (L ∪ R) b x H (u + reduced p R c) := by
  obtain ⟨z,A,ha,a,h1,n,hn,t,h2,h3⟩ := h
  have hh : Disjoint A R := (hdis.mono_right ha).symm
  refine ⟨z,A ∪ R,union_subset_union ha (Subset.refl _),a+c,?_,n,hn,t,h2,?_⟩
  · rw [← insert_union]; exact h1.glue hr
  · rw [reduced_union hh]; linarith only [h3]

theorem Stem.pool (h : Stem g N q p L b x H u) (hr : L ⊆ R) :
    Stem g N q p R b x H u := by
  obtain ⟨y,S,hs,he⟩ := h
  exact ⟨y,S,hs.trans hr,he⟩

theorem Stem.branch (R : Finset V) (hc : d.Covers)
    (h1 : Stem g N (d.arc b) p L b x S a) (h2 : Stem g N (d.arc b) p L b x T c)
    (hdis : Disjoint S T) :
    Stem g N (d.arc b) p R b x (S ∪ T) (a+c) := by
  obtain ⟨i,hi,hl⟩ := h1.close hc
  obtain ⟨j,hj,hr⟩ := h2.close hc
  rw [Stem]
  refine ⟨x,∅,empty_subset _,0,(rooted.empty _ _ _).head,i+j,?_,_,hl.both hr,?_⟩
  · rw [card_union_of_disjoint hdis]; omega
  · simp only [reduced,value,sum_empty,mul_zero,sub_zero,zero_add,Nat.cast_add]
    exact le_of_eq (by ring)

end Band
end
end R67.Net
