import Word3.RankBoot

/-! Construct the side descriptors required by both evaluators from the
single deployed state. The private IDs are read for each occurrence of
a candidate and need only be consistent on one side. -/

namespace Word3.Rank.Deploy
open Word3.Ram DotRam Carry Collision Grouped Partition
variable {p k a b c s w l base pos offset j : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store} {P : Plan p J.dim a (b+c)}

def keysSide (v : Fin l → ℤ) (base pos offset : ℕ) (key : ℤ → ℕ) : Side ℤ where
  loc := ⟨base,pos,(primaries v).length⟩
  items := unique v
  key := key
  pos := moved offset v
  length := List.length_map v
  unique := Collision.nodup v

theorem index_exists {v : Fin l → ℤ} {a : ℤ} (h : a ∈ unique v) :
    ∃ i : Fin l, v i = a ∧ primaryIndex v a = i.val := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl,primary_index v i hi⟩

namespace Job

structure Amount (J : Job p k) (s w : ℕ) : Prop extends J.Fits s w where
  table : J.tmp+(2*p+2*p^k+4)*J.n ≤ s
  stride : BinData.width p k ≤ w
  pair : J.n^2+J.n^2 ≤ w
  products : (J.n+1)^k ≤ w
  coordinates : J.dim^k ≤ w
  accum : BinData.cap p k J.dim J.n ≤ w

theorem Amount.for_side (valid : J.Valid) (fit : J.Amount s w)
    {v : Fin l → ℤ} (hl : l ≤ J.n) (x : ℤ → Dig p J.dim)
    {key : ℤ → ℕ} (hk : Codes (unique v).toFinset (P.full ∘ x) key (unique v).length)
    (ht : 25 ≤ j) (hu : j+2 < 35) (hn : offset+l ≤ J.total)
    (htag : J.ids ≤ base) (htag' : base+J.n ≤ J.positions)
    (hp₀ : J.positions ≤ pos) (hp₁ : pos+J.n ≤ J.tmp) :
    BinData.Conditions J.shared (keysSide v base pos offset key) P x J.digits j k s w := by
  let R := keysSide v base pos offset key
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have hcount := (primaries_length v).trans hl
  have length : R.loc.len ≤ J.n := hcount
  have bound : BinData.finishAt J.shared R p k ≤ s := by
    rw [BinData.finish_size]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ length) _).trans fit.table
  have size : top J.shared R p ≤ s := by
    have htop : top J.shared R p ≤ BinData.finishAt J.shared R p k := by
      unfold BinData.finishAt Partition.endAt outBase
      omega
    exact htop.trans bound
  have hx (i) (hi : i ∈ R.items) : R.pos i < J.total := by
    obtain ⟨r,_,he⟩ := index_exists (v := v) hi
    change offset+primaryIndex v i < _
    omega
  have descriptor : Shape J.shared R.loc p j s := by
    refine ⟨ht,?_,?_,?_,?_,?_,?_,size⟩
    · change j+2 < J.tmp;omega
    · change 22 ≤ base;omega
    · change 22 ≤ pos;omega
    · change base+R.loc.len ≤ J.tmp;omega
    · change pos+R.loc.len ≤ J.tmp;omega
    · change 22 ≤ J.rows;omega
  refine ⟨descriptor,hu,hk,hx,reg.dim,fit.pwidth,reg.dimension.trans (by
    have := reg.digitsAddr;omega),fit.width,fit.stride,?_,?_,fit.coordinates,bound,
    by omega,?_,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left length 2).trans ((Nat.le_add_right _ _).trans fit.pair)
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right length 1) k).trans fit.products
  · change 60+k ≤ base;omega
  · change 60+k ≤ pos;omega
  · change 60+k ≤ J.rows;omega
  intro i hi
  have he := Nat.mul_le_mul_right J.dim (hx i hi)
  rw [Nat.succ_mul] at he
  have := reg.digitsEnd
  change J.digits+R.pos i*J.dim+J.dim ≤ J.tmp
  omega

end Job
end Word3.Rank.Deploy
