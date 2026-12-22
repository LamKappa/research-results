import RP.SF167.BandTrim
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}
variable {f : Table g N p (L ∪ H)}


/-- Hold back the nearest full segment. The current station is not
charged any connection toll until it has at least k high marks. -/
def Suffix (f : Table g N p (L ∪ H)) (k : ℕ) (x y : V) (B : Finset V) (t : ℚ) :=
  (x=y ∧ B=∅ ∧ t=0) ∨
  k ≤ (B ∩ H).card ∧ (B ∩ H).card ≤ 2*k ∧
    ∃ v a b, g.rooted N x (insert v B) a ∧
      Trip g N (f.arc (peak p (L ∪ H))) v y b ∧ reduced p B a + b = t

def Carry (f : Table g N p (L ∪ H)) (k : ℕ) (x y : V) (S : Finset V) (u : ℚ) :=
  ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (A ∩ H).card < k ∧
    ∃ v a t, g.rooted N x (insert v A) a ∧ Suffix f k v y B t ∧ reduced p A a + t ≤ u

theorem Suffix.release (hs : Spaced p L H k) (hf : f.Short k)
    (h : Suffix f k x y B t) (hb : B ⊆ L ∪ H) :
    ∃ a ≤ t, Trip g N (f.arc (peak p (L ∪ H))) x y a := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hm,hu,v,a,b,hc,ht,rfl⟩
  · exact ⟨0,le_rfl,.stay _⟩
  have hw := Trip.go (q:=f.arc (peak p (L ∪ H))) (rooted_reach hc (mem_insert_self _ _))
  exact ⟨_,add_le_add (block_ready hs hf hb hm (by omega) hc) le_rfl,hw.thenGo ht⟩

theorem repack (hs : Spaced p L H k) (hf : f.Short k)
    (ha : A ⊆ S) (hb : B ⊆ S) (hl : S ⊆ L ∪ H)
    (hd : Disjoint A B) (hm : (A ∩ H).card ≤ 2*k)
    (hw : g.rooted N x (insert v A) a) (ht : Suffix f k v y B t)
    (hu : reduced p A a+t ≤ u) : Carry f k x y S u := by
  rcases lt_or_ge (A ∩ H).card k with h1|h1
  · exact ⟨A,ha,B,hb,hd,h1,v,a,t,hw,ht,hu⟩
  obtain ⟨b,hb',htrip⟩ := ht.release hs hf (hb.trans hl)
  refine ⟨∅,empty_subset _,A,ha,disjoint_empty_left _,by simpa using hs.pos,
    x,0,reduced p A a + b,(rooted.empty _ _ _).head,
    .inr ⟨h1,hm,v,a,b,hw,htrip,rfl⟩,?_⟩
  simp only [reduced,value,sum_empty,mul_zero,sub_zero,zero_add] at hu ⊢
  linarith only [hu,hb']

theorem Carry.loosen (h : Carry f k x y S u) (hs : S ⊆ T) (hu : u ≤ t) :
    Carry f k x y T t := by
  obtain ⟨A,ha,B,hb,hd,hc,v,a,b,h1,h2,h3⟩ := h
  exact ⟨A,ha.trans hs,B,hb.trans hs,hd,hc,v,a,b,h1,h2,h3.trans hu⟩

theorem Carry.lift (h : Carry f k x y S u) (he : g.StepEdge N i w x) :
    Carry f k w y S (g.cost i+u) := by
  obtain ⟨A,ha,B,hb,hd,hc,v,a,b,h1,h2,h3⟩ := h
  exact ⟨A,ha,B,hb,hd,hc,v,_,b,rooted.via he h1,h2,
    by unfold reduced at h3 ⊢;linarith only [h3]⟩

theorem Carry.grow (hs : Spaced p L H k) (hf : f.Short k)
    (h : Carry f k x y S u) (hr : Remainder g N p H k x T t)
    (hd : Disjoint S T) (hl : S ∪ T ⊆ L ∪ H) :
    Carry f k x y (S ∪ T) (u+t) := by
  obtain ⟨A,ha,B,hb,hd',hc,v,a,b,h1,h2,h3⟩ := h
  obtain ⟨R,hR,hc',c,hr',he⟩ := hr
  have hdis := hd.mono ha hR
  refine repack hs hf (union_subset_union ha hR) (hb.trans subset_union_left) hl
    (disjoint_union_left.mpr ⟨hd',hd.symm.mono hR hb⟩) ?_ (v:=v) (a:=a+c) ?_ h2 ?_
  · rw [mark_count hdis]
    omega
  · rw [← insert_union]
    exact h1.glue hr'
  · rw [reduced_union hdis]
    linarith only [h3,he]

end Band
end
end R67.Net
