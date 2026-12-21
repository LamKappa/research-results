import Word3.RankDriver
import Word3.RankPanelPadded

/-! A mixed-radix key of the three stored labels. Equality of keys is
precisely equality of the full projection, including for zero-length
blocks. Histogram counts count distinct values, never occurrences. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition Packed Grouped Collision Finset
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u v : Store}

abbrev Final (J : Job p k) := Plan p J.dim J.h (J.l+J.t)

def combine (J : Job p k) (a b c : ℕ) := (a*p^J.l+b)*p^J.t+c

def fullKey (J : Job p k) (P : J.Final) (v : Dig p J.dim) :=
  J.combine (pack (P.high v)) (pack (middleMap J.l J.t P v)) (pack (tailMap J.l J.t P v))

variable {P : J.Final}

theorem point_key (i : Fin J.total) :
    J.fullKey P (J.all i) = J.combine (J.HCode P i) (J.DCode J.l J.t P i) (J.TCode J.l J.t P i) :=
  rfl

omit hp in
theorem combination {a b c : ℕ} (ha : a < p^J.h) (hb : b < p^J.l) (hc : c < p^J.t) :
    J.combine a b c < J.power := by
  rw [power,pow_add,pow_add]
  exact joint_bound (joint_bound ha hb) hc

theorem key_bound (v : Dig p J.dim) : J.fullKey P v < J.power :=
  combination (pack_lt _) (pack_lt _) (pack_lt _)

theorem packed_eq {m : ℕ} (x y : Dig p m) : pack x = pack y ↔ x = y :=
  ⟨fun he => by simpa only [unpack_pack] using congrArg (unpack p m) he,congrArg _⟩

theorem key_exact (x y : Dig p J.dim) : J.fullKey P x = J.fullKey P y ↔ P.full x = P.full y := by
  unfold fullKey combine
  rw [joint_unique (pack_lt _) (pack_lt _),joint_unique (pack_lt _) (pack_lt _),
    packed_eq,packed_eq,packed_eq]
  change _ ↔ (P.high x,P.low x) = (P.high y,P.low y)
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hh,hm⟩,ht⟩
    refine ⟨hh,?_⟩
    funext i
    by_cases hi : i.val < J.t
    · exact congrFun ht ⟨i.val,hi⟩
    have h : (⟨J.t+(i.val-J.t),by omega⟩ : Fin (J.l+J.t)) = i := Fin.ext (by simp;omega)
    have he := congrFun hm ⟨i.val-J.t,by omega⟩
    change P.low x ⟨J.t+(i.val-J.t),by omega⟩ = P.low y ⟨J.t+(i.val-J.t),by omega⟩ at he
    rwa [h] at he
  rintro ⟨hh,hl⟩
  exact ⟨⟨hh,funext fun _ => congrFun hl _⟩,funext fun _ => congrFun hl _⟩

theorem distinct_collision {A : Finset ℤ} {g : ℤ → Dig p J.dim} {a : ℤ}
    (ha : a ∈ A) :
    (Word3.Labels.collides A (P.full ∘ g) a).toNat =
      if 1 < freq A (J.fullKey P ∘ g) (J.fullKey P (g a)) then 1 else 0 := by
  let U := fiber A (J.fullKey P ∘ g) (J.fullKey P (g a))
  have hx : a ∈ U := mem_filter.mpr ⟨ha,rfl⟩
  have he : Word3.Labels.collides A (P.full ∘ g) a = true ↔ 1 < U.card := by
    rw [Word3.Labels.collides,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,hkey,hne⟩
      exact one_lt_card.mpr ⟨b,mem_filter.mpr ⟨hb,(key_exact _ _).mpr hkey⟩,a,hx,hne⟩
    intro h
    have H : ∃ b ∈ U, b ≠ a := by
      by_contra! hbad
      have sub : U ⊆ {a} := fun i hi => mem_singleton.mpr (hbad i hi)
      have hh := card_le_card sub
      simp at hh
      omega
    obtain ⟨b,hb,hne⟩ := H
    exact ⟨b,(mem_filter.mp hb).1,(key_exact _ _).mp (mem_filter.mp hb).2,hne⟩
  change _ = if 1 < U.card then 1 else 0
  simp only [← he]
  cases Word3.Labels.collides A (P.full ∘ g) a <;> decide

def persistent (J : Job p k) (m u : Store) :=
  ∀ i, 22 ≤ i → i < J.tmp → i < J.O+3*J.total ∨ J.M ≤ i → u i = m i

theorem persistent.trans (h : J.persistent m u) (hu : J.persistent u v) :
    J.persistent m v := fun _ hi he ho => (hu _ hi he ho).trans (h _ hi he ho)

theorem persistent.fixed (h : J.persistent m u) (reg : J.Regions s w) : J.preserve m u := by
  have ord := reg.order
  have := reg.full
  intro i hi
  unfold retainedSlot inputSlot at hi
  exact h _ (by omega) (by omega) (by omega)

theorem persistent.state (h : J.persistent m u) (valid : J.Valid) (reg : J.Regions s w)
    (hm : J.State J.l J.t P m) : J.State J.l J.t P u := by
  have ord := reg.order
  have := reg.full
  refine ⟨hm.fixed.move valid reg (h.fixed reg),offsets_move reg valid hm.offsets ?_,
    hm.ids.move valid reg ?_,⟨?_,?_,?_⟩,hm.counts.move ?_⟩
  · exact fun _ hi hu => h _ (by omega) (by omega) (by omega)
  · exact fun _ hi hu => h _ (by omega) (by omega) (by omega)
  · exact fun i => (h _ (by omega) (by omega) (by omega)).trans (hm.labels.high i)
  · exact fun i => (h _ (by omega) (by omega) (by omega)).trans (hm.labels.middle i)
  · exact fun i => (h _ (by omega) (by omega) (by omega)).trans (hm.labels.tail i)
  exact fun _ hi hu => h _ (by omega) (by omega) (by omega)

end Word3.Rank.Deploy.Job
