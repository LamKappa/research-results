import DD.Time.Project
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {I : Γ.I → Type}
    [∀ i, Enc (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {J : ∀ i, Finset (I i)} {x a c : ∀ i, I i → ℚ}
    {r : ∀ i, (I i → ℚ) × ℚ}
    {R : ∀ i, List ((I i → ℚ) × ℚ)} {ε δ : Γ.I → ℚ} {N : Γ.I → ℕ}


variable {L : ∀ i, List (I i → ℚ)}

theorem low_select (hc : Fast Γ c) (h : Fast Γ J) (p : Fast Γ x) (q : Fast Γ a) :
    Fast Γ (fun i => LLP.keep (J i) (c i) (x i) (a i)) :=
  Fast.ite ((dot h hc q).qlt (dot h hc p)) q p

theorem list_min (dom : Universe Γ I) (h : Fast Γ J) (s : Fast Γ L) (val : Fast Γ c) :
    Fast Γ (fun i => LLP.cheapest (J i) (c i) (L i)) := by
  let seed := fun i => (L i).head?.getD (fun _ => (0:ℚ))
  have g : Fast Γ seed := s.head?.getD (zeroRow dom)
  let op := fun i => LLP.keep (J i) (c i)
  have space : Fast.PrefixBound Γ L seed op := by
    refine ⟨_,g.space.add s.space,?_⟩
    intro i a sub
    have e : a.foldl (op i) (seed i) ∈ seed i :: a := among .. 
    rcases List.mem_cons.mp e with v|v
    · rw [v];exact Nat.le_add_right ..
    · exact (size_mem (sub.subset v)).trans (Nat.le_add_left ..)
  apply (s.foldl g op space ?_).congr
  · intro i
    unfold seed op
    cases u : L i with
    | nil => rfl
    | cons x t =>
      change (x::t).foldl _ x = _
      rw [List.foldl_cons,LLP.cheapest]
      simp only [LLP.keep,lt_self_iff_false,ite_false]
  · exact fun u _ _ a b _ _ => low_select (val.via u) (h.via u) a b

theorem minimize (dom : Universe Γ I) (h : Fast Γ J) (s : Fast Γ R) (val : Fast Γ c)
    (n : Fast Γ N) (sn : Small Γ N) :
    Fast Γ (fun i => LLP.minimize (J i) (R i) (c i) (N i)) := by
  have eps := (Fast.const (1:ℚ)).qdiv n.cast
  have step := eps.qdiv (((Fast.const (4:ℚ)).qmul h.card.cast).qadd (Fast.const (1:ℚ)))
  have count := (((h.card.nadd (Fast.const 1)).nmul
    (((Fast.const 4).nmul h.card).nadd (Fast.const 1))).nmul n).nmul n
  have size := (((h.cardBound.plus 1).mul (((Poly.const 4).mul h.cardBound).plus 1)).mul sn).mul sn
  exact list_min dom h (trial_bound dom h s val eps step count size) val

end
end DD.Time
