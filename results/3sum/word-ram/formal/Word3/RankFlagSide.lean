import Word3.RankFlagSetup

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Grouped Collision
variable {p k s w a b q t n l ptr off : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : J.Final} {m u : Store}

theorem inner.trans (h : J.inner m u) {v : Store} (h' : J.inner u v) :
    J.inner m v := fun _ hi hu => (h' _ hi hu).trans (h _ hi hu)

theorem inner.cursor (h : J.inner m u) (reg : J.Regions s w)
    (e : cursor a b ptr n J.tmp m) : cursor a b ptr n s u := by
  have ord := reg.order
  obtain ⟨he,hl,hu,hv⟩ := e
  refine ⟨?_,hl,by omega,(h _ hl hu).trans hv⟩
  by_cases h₀ : a = 0
  · rw [ite_eq_left h₀] at he ⊢
    exact he
  rw [ite_eq_right h₀] at he ⊢
  exact ⟨he.1,by omega,(h _ he.1 he.2.1).trans he.2.2⟩

def flagSide (k a b q t : ℕ) : Code :=
  .seq (clearTable k) <|
  .seq (block (iterator a b)) <|
  .seq (.loop 1 (useKey k false)) <|
  .seq (block (iterator q t)) (.loop 1 (useKey k true))

def sidePrice (J : Job p k) := J.power*54 + 626*J.n + 204

theorem flagSide_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (room : J.tmp+J.power ≤ s) (state : J.State J.l J.t P m)
    (v : Fin l → ℤ) (x : ℤ → Dig p J.dim)
    (size : l ≤ J.n) (top : off+l ≤ J.total)
    (mem : data m ptr (unique v) (moved off v))
    (hl : 22 ≤ ptr) (hu : ptr+l ≤ J.tmp)
    (raw : ∀ i : Fin l, J.all ⟨off+i.val,by change off+i.val < J.total;omega⟩ = x (v i))
    (fill : cursor a b ptr (primaries v).length J.tmp m)
    (mark : cursor q t off l J.tmp m) :
    ∃ out time, Run I r s w (flagSide k a b q t) m out time ∧ time ≤ J.sidePrice ∧
      (∀ i : Fin l, out (J.flags+(off+i.val)) =
        ↑(Word3.Labels.collides (keys v) (P.full ∘ x) (v i)).toNat) ∧
      (∀ j, 22 ≤ j → j < J.tmp → j < J.flags+off ∨ J.flags+off+l ≤ j → out j = m j) := by
  have ord := reg.order
  have := reg.full
  have nw : J.n < w := by have := reg.idEnd;omega
  have len : (unique v).length = (primaries v).length := List.length_map _
  have count := primaries_length v
  let key := J.fullKey P ∘ x
  obtain ⟨u,ru,zero,fu⟩ := clearTable_run I r reg room state key
  obtain ⟨y,ry,iy,fy⟩ := iterator_run I r reg.short (fu.cursor reg fill) (by omega) (by omega)
  have hy : J.inner m y := fu.trans (fun _ hi _ => fy _ hi)
  have input : data y ptr (unique v) (moved off v) :=
    data_move mem (fun _ hi hj => hy _ (by omega) (by omega))
  have init : J.histogram key ∅ y :=
    fun _ hi => (fy _ (by omega)).trans (zero _ hi)
  have seen : ∀ a ∈ unique v, ∃ i : Fin J.total,
      moved off v a = i.val ∧ J.fullKey P (J.all i) = key a := by
    intro z hz
    obtain ⟨i,rfl,he⟩ := index_exists hz
    refine ⟨⟨off+i.val,by omega⟩,?_,?_⟩
    · simp [moved,he]
    rw [raw]
    rfl
  rw [← len] at iy
  obtain ⟨z,rz,hist,fz⟩ := fill_run I r valid reg room key (moved off v)
    (hy.frame.state valid reg state) iy hl (by omega) input (by simp;omega)
    (Collision.nodup v) (by simp) init seen
  rw [Finset.empty_union,primaries_keys] at hist
  have hz := hy.trans fz
  obtain ⟨d,rd,id,fd⟩ := iterator_run I r reg.short (hz.cursor reg mark) (by omega) (by omega)
  have hd : J.inner m d := hz.trans (fun _ hi _ => fd _ hi)
  have counts : J.histogram key (keys v) d :=
    fun _ hi => (fd _ (by omega)).trans (hist _ hi)
  obtain ⟨out,ro,flags,fo⟩ := mark_run I r valid reg room
    (hd.frame.state valid reg state) id top ((card_keys v).trans size) counts
  refine ⟨_,_,.seq ru (.seq ry (.seq rz (.seq rd ro))),by unfold sidePrice;omega,?_,
    fun _ hi hu he => (fo _ hi he).trans (hd _ hi hu)⟩
  intro i
  have h := flags ⟨off+i.val,by omega⟩ (by simp) (by simp)
  rw [raw] at h
  rw [distinct_collision (key_mem v i)]
  exact h

end Word3.Rank.Deploy.Job
