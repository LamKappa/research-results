import RP.SF167.PortPicks
namespace R67.Parcel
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


def room (g : Net V E D) (a : I → Pouch D) (b : ℚ) (x y : V) (T : Finset I) :=
  (∀ i ∈ T, Link g x (g.ask (a i center)).1 b) ∧ ∀ i ∈ T, Link g (g.ask (a i center)).1 y b

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Link.weaken (h : Link g x y b) (he : b ≤ c) : Link g x y c := by
  obtain ⟨F,h1,h2⟩ := h
  exact ⟨F,h1,h2.trans he⟩

omit [Fintype V] [DecidableEq V] in
theorem Link.reachable (h : Link g x y c) : g.walk univ x y := by
  obtain ⟨F,hf,_⟩ := h
  exact g.lift_walk hf (subset_univ _)

theorem offer_of_wire (ht : T ⊆ S) (ht' : T.card ≤ r)
    (h1 : witnessed g a T X) (h2 : room g a b x y T)
    (hw : Wire g univ (jointPrice g q h) x (insert y X) n c) :
    ∃ z ≤ c, (x,y,T,z) ∈ pieces g a S q h b r n := by
  obtain ⟨R,hR,k,hk,z,hz,he⟩ := hw
  refine ⟨z,hz,in_pieces.mpr ⟨ht,ht',R,plans_spec.mpr ⟨k,hk,he⟩,
    hR (mem_insert_self _ _),?_,?_,?_⟩⟩
  · exact fun i hi j => ⟨hR (mem_insert_of_mem (h1 _ hi j).1),hR (mem_insert_of_mem (h1 _ hi j).2)⟩
  · exact fun _ hi => ⟨direct_le (h2.1 _ hi),(h2.1 _ hi).reachable⟩
  · exact fun _ hi => ⟨direct_le (h2.2 _ hi),(h2.2 _ hi).reachable⟩

theorem ordinary_in (r : ℕ) (hn : 1 ≤ n) (hw : g.walk univ x y) :
    ∃ z ≤ jointPrice g q h x y, (x,y,∅,z) ∈ pieces g a S q h b r n := by
  have hc : Wire g univ (jointPrice g q h) x (insert y ∅) n (jointPrice g q h x y) :=
    (Wire.single hw).relax (Subset.refl _) hn le_rfl
  obtain ⟨z,hz,he⟩ := offer_of_wire (a:=a) (b:=b) (empty_subset S)
    (show (∅ : Finset I).card ≤ r by simp) (by simp [witnessed]) (by simp [room]) hc
  exact ⟨z,hz,he⟩

def device (U : Finset (Spec V I)) (u tax : I → ℚ) : Device V I ↥U where
  src d := d.val.1
  dst d := d.val.2.1
  info d :=
    ⟨d.val.2.2.1,d.val.2.2.2 - (∑ i ∈ d.val.2.2.1, u i) + ∑ i ∈ d.val.2.2.1, tax i⟩

theorem evaluate (hd : Desk g a u L h q)
    (hc : (x,y,T,c) ∈ pieces g a S q h b r n) :
    ∃ X, Panel g a L u h x X c ∧ witnessed g a T X ∧ y ∈ X ∧ room g a b x y T := by
  obtain ⟨_,_,X,hX,hy,h1,h2,h3⟩ := in_pieces.mp hc
  obtain ⟨k,_,hm⟩ := plans_spec.mp hX
  have hh := hd.run hm (Panel.zero _ _ _ _ _ _)
  rw [zero_add] at hh
  exact ⟨X,hh,h1,hy,fun _ h => (direct_link (h2 _ h).2).weaken (h2 _ h).1,
    fun _ h => (direct_link (h3 _ h).2).weaken (h3 _ h).1⟩

theorem make_book (hd : Desk g a u L h q) (hsep : Disjoint L S)
    (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (m:ℚ)*t) (r n : ℕ) :
    Standalone g a (L ∪ S) u ∨ Book g a L S u h b t m
      (device (pieces g a S q h b r n) u tax) := by
  let U := pieces g a S q h b r n
  by_cases gain : ∃ j ∈ U, j.2.2.2 < ∑ i ∈ j.2.2.1, u i
  · obtain ⟨⟨x,y,B,c⟩,hj,he⟩ := gain
    obtain ⟨X,hX,hw,hy,_⟩ := evaluate hd hj
    have hb' : B ⊆ S := (in_pieces.mp hj).1
    exact .inl ((hX.profit hw (hsep.mono_right hb') hy (sub_neg.mpr he)).allow
       (union_subset_union (Subset.refl _) hb'))
  · push Not at gain
    refine .inr ⟨hd.fee,hb,hh,ht,hm,?_,?_,?_⟩
    · rintro ⟨⟨x,y,B,c⟩,hj⟩
      exact (in_pieces.mp hj).1
    · rintro ⟨⟨x,y,B,c⟩,hj⟩ ⟨i,hi⟩
      have hB : B ⊆ S := (in_pieces.mp hj).1
      have ha : t ≤ ∑ v ∈ B, tax v := (htax _ (hB hi)).trans
        (single_le_sum (fun _ hv => ht.trans (htax _ (hB hv))) hi)
      exact ha.trans (le_add_of_nonneg_left (sub_nonneg.mpr (gain _ hj)))
    · rintro H ⟨⟨x,y,B,c⟩,hj⟩
      obtain ⟨X,hX,hw,hy,h1,h2⟩ := evaluate hd hj
      have hB : B ⊆ S := (in_pieces.mp hj).1
      have hd' := hsep.mono_right hB
      have htax' : 0 ≤ ∑ v ∈ B, tax v := sum_nonneg fun _ hv => ht.trans (htax _ (hB hv))
      refine ⟨add_nonneg (sub_nonneg.mpr (gain _ hj)) htax',hd',?_,h1,h2⟩
      intro P hx hf
      obtain ⟨Q,hq,_,hc⟩ := hX.run hw hd' hx hy hf
      exact ⟨Q,hq,hc.trans (add_le_add (le_add_of_nonneg_right htax') le_rfl)⟩

end
end R67.Parcel
