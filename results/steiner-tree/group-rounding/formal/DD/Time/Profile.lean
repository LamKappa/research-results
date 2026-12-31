import DD.Time.Menu
import DD.Scale.Column
import DD.Time.Engine
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {G : ∀ i, Network (V i) (E i)} {w : ∀ i, E i → ℚ}
    {vs T : ∀ i, List (V i)} {es : ∀ i, List (E i)}
    {P : ∀ i, Finset (E i)} {r : ∀ i, V i}
    {f g : ∀ i, V i → V i} {b : Γ.I → ℚ} {N : Γ.I → ℕ}


section
variable {A : Type} [Enc A]
instance encodeColumn (k : ℕ) : Enc (Column.Id A k) :=
  ⟨fun i => put i.val,fun _ _ e => Subtype.ext (Enc.inj e)⟩
end

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] in
theorem forget {k : ℕ} {d : ∀ i, Column.Id (V i) k} (x : Fast Γ d) :
    Fast Γ (fun i => (d i).val) := x.of_put fun _ => rfl

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] in
theorem card_scope (k : ℕ) {Y : ∀ i, Finset (V i)} (s : Fast Γ Y) :
    Fast Γ (fun i => Column.cap k (Y i)) := by
  have matchSize := s.card.nle (Fast.const k)
  apply (Fast.ite matchSize s Fast.emptySet).of_put
  intro i
  by_cases m : (Y i).card ≤ k
  · rw [ite_eq_left m,Column.cap,dite_eq_left m];rfl
  · rw [ite_eq_right m,Column.cap,dite_eq_right m];rfl

theorem column_domain (k : ℕ) (dom : Universe Γ V) :
    Universe Γ (fun i => Column.Id (V i) k) := by
  have v := (words dom.setList k).map (fun _ => Column.cap k)
    (fun _ _ s _ => card_scope k s)
  exact v.domain fun i => Column.all k _ (fun _ => mem_canonical.mpr (Finset.mem_univ _))

omit [∀ i, Fintype (V i)] in
theorem column_ids (k : ℕ) (t : Fast Γ T) :
    Fast Γ (fun i => Column.ids k (T i)) :=
  (groups t k).map (fun _ => Column.cap k) (fun _ _ s _ => card_scope k s)

theorem column_data (k : ℕ) (dom : Universe Γ V) :
    Fast Γ (fun i (j : Column.Id (V i) k) => j.val) ∧
    Fast Γ (fun i => Column.singleton (V:=V i) k) :=
  ⟨(column_domain k dom).tabulate _ (fun _ _ x => forget x),
    dom.tabulate _ (fun _ _ x => card_scope k x.setSingleton)⟩

end
end DD.Time
