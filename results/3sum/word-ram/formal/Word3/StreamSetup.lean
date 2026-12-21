import Word3.StreamHeader
import Word3.StreamScaled

/-!
Derive the complete descriptor bank, including all powers, slab addresses
and transpose dimensions, using only the runtime pair (d,e). The first data
word is at the end of the reusable maximum-size workspace.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

namespace Meta

variable {i j a b c o R d Y Z e N t h u v A B : ℕ} {m : Store} {D : Device}

def init (i j a b c o R Y Z : ℕ) :=
  Code.seq (compute 10 (plan i j a b c o R Y Z)) (emit 29 fields)

def budget (d e : ℕ) := 1+9*(91+39*(d+e))+price fields+1

theorem prepare (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hs : 97 ≤ D.words) (h₀ : m 0 = (d : ℤ)) (h₁ : m 1 = (e : ℤ))
    (hB : 97 ≤ B) (hw : 16*B^2 ≤ D.limit)
    (hRank : R ≤ D.limit) (hTail : Z ≤ D.limit)
    (hr : R^d ≤ B) (hz : Z^e ≤ B) :
    ∃ n k, Run D.input D.length D.words D.limit (init i j a b c o R Y Z) m n k ∧
      k ≤ budget d e ∧ Headers (packedPorts i j a b c o R d Y Z e) i j a b c o R d Y Z e n ∧
      ∀ l ≥ 97, n l = m l := by
  have hfit : B ≤ D.limit := by
    have h := Nat.mul_le_mul_right B (show 1 ≤ B by omega)
    rw [Nat.one_mul,←Nat.pow_two] at h
    omega
  have hd := (fit_depth hR d).trans hr
  have he := (fit_depth hZ e).trans hz
  obtain ⟨hA,hC,hE⟩ := T.main.legs d
  obtain ⟨hI,hJ,hO⟩ := T.small d
  have hY' := (Nat.pow_le_pow_left (radix_le T.front.left) e).trans hz
  have hfields : Small (powers i j a b c o R d Y Z e) B := by
    intro q
    cases q <;> rw [powers] <;> omega
  have hia := radix_le T.main.first.left
  have hjb := radix_le T.main.second.left
  have hoc := radix_le T.main.last.result
  have har := radix_le T.main.core.left
  have hbr := radix_le T.main.core.right
  have hcr := radix_le T.main.core.result
  have hyz := radix_le T.front.left
  have hgood : ∀ k ∈ plan i j a b c o R Y Z, Good D.limit d e k := by
    intro k hk
    simp only [plan, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Good,arg] <;> omega
  obtain ⟨z,k,r₁,hk,hz',hf⟩ := compute_run (p := 10)
    hs h₀ h₁ (hd.trans hfit) (he.trans hfit) _ hgood le_rfl (by simp [plan])
  have havail := powers_ready ((hf _ (by decide)).trans h₀) ((hf _ (by decide)).trans h₁) hz'
  obtain ⟨n,l,r₂,hl,hout,hg⟩ := emit_run (p := 29) hs havail hB hfields hw
    fields fields_weight le_rfl (by rw [fields_length])
  have hlen : (plan i j a b c o R Y Z).length = 9 := rfl
  rw [hlen] at hk
  exact ⟨n,_,.seq r₁ r₂,by unfold budget; omega,fields_header hout,
    fun q hq => (hg _ (.inr (.inr hq))).trans (hf _ (by omega))⟩

end Meta

variable {i j a b c o R d Y Z e N t h u v A B : ℕ} {m : Store} {D : Device}
    {x : Index i d → Vec Y e} {y : Index j d → Vec Y e}

def Pipeline.program (T : Pipeline i j a b c o R Y Z) (A B : ℕ) :=
  Code.seq (Meta.init i j a b c o R Y Z) (T.finish A B)

def Pipeline.budget (T : Pipeline i j a b c o R Y Z) (d e : ℕ) :=
  Meta.budget d e + T.finishedTicks d e + 1

def Pipeline.wordExp (T : Pipeline i j a b c o R Y Z) (A B t h u v : ℕ) :=
  T.finishedWidth A B t h u v + bits (T.program A B).size + bits R + bits Z +
    (4+2*(7+t+h)) + u + v

theorem Pipeline.word_bounds (T : Pipeline i j a b c o R Y Z)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    {w : ℕ} (hw : N^T.wordExp A B t h u v ≤ w) :
    (T.program A B).size ≤ w ∧ pipelineSpace i j a b c o R d Y Z e ≤ w ∧
    N^T.finishedWidth A B t h u v ≤ w ∧ R ≤ w ∧ Z ≤ w ∧
    97 ≤ N^(7+t+h) ∧ 16*(N^(7+t+h))^2 ≤ w ∧
    R^d ≤ N^(7+t+h) ∧ Z^e ≤ N^(7+t+h) ∧ N^u ≤ w ∧ N^v ≤ w := by
  have hn : 0 < N := by omega
  have hc : ∀ j ≤ T.wordExp A B t h u v, N^j ≤ w :=
    fun _ hj => (Nat.pow_le_pow_right hn hj).trans hw
  refine ⟨(fixed_le hN _).trans (hc _ (by unfold wordExp; omega)),
    (T.space_fit (u := u) (v := v) hN hR hr hz).trans
      (hc _ (by unfold wordExp finishedWidth; omega)),hc _ (by unfold wordExp; omega),
    (fixed_le hN _).trans (hc _ (by unfold wordExp; omega)),
    (fixed_le hN _).trans (hc _ (by unfold wordExp; omega)), ?_, ?_,
    hr.trans (Nat.pow_le_pow_right hn (by omega)),hz.trans (Nat.pow_le_pow_right hn (by omega)),
    hc _ (by unfold wordExp; omega),hc _ (by unfold wordExp; omega)⟩
  · exact (show 97 ≤ 2^7 by decide).trans ((Nat.pow_le_pow_left hN 7).trans
      (Nat.pow_le_pow_right hn (by omega)))
  · apply le_trans _ (hc (4+2*(7+t+h)) (by unfold wordExp; omega))
    rw [Nat.pow_add N 4, Nat.mul_comm 2 (7+t+h), Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 4)

theorem ready_run (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hA : 0 < A) (hB : 0 < B)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hs : pipelineSpace i j a b c o R d Y Z e ≤ D.words) (hsw : D.words ≤ D.limit)
    (hw : N^T.wordExp A B t h u v ≤ D.limit)
    (h₀ : m 0 = (d : ℤ)) (h₁ : m 1 = (e : ℤ)) (hfit : Fits D.limit m)
    (hx : Slab m (packedPorts i j a b c o R d Y Z e).left (numbered x))
    (hy : Slab m (packedPorts i j a b c o R d Y Z e).right (numbered y))
    (hX : ∀ k, Bounded (x k) (N^u)) (hV : ∀ k, Bounded (y k) (N^v)) :
    let P := packedPorts i j a b c o R d Y Z e
    (T.program A B).size ≤ D.limit ∧
      ∃ n l, Run D.input D.length D.words D.limit (T.program A B) m n l ∧
        Fits D.limit n ∧ l ≤ T.budget d e ∧
        Slab n P.result (numbered (T.result A B x y)) ∧
        (∀ k ≥ 97, (workEnd 97 R d Z e ≤ k ∧ k < P.leftTemp) ∨
          pipelineSpace i j a b c o R d Y Z e ≤ k → n k = m k) := by
  obtain ⟨hcode,_,hfinish,hrank,htail,hlarge,hbase,hr',hz',_,_⟩ :=
    T.word_bounds hN hR hr hz hw
  let P := packedPorts i j a b c o R d Y Z e
  have hroom : Room D.words i j a b c o R d Y Z e P := by
    have h := packedPorts_ok i j a b c o R d Y Z e
    exact {h with result := h.result.trans hs}
  have hroom' := hroom
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hroom'
  have hwin : workEnd 97 R d Z e ≤ P.left := h1
  have hlo : 97 ≤ P.left := by unfold workEnd at hwin; omega
  obtain ⟨z,k,hinit,hk,hdesc,hkeep⟩ := Meta.prepare (D := D)
    T ha hb hc hR hZ hi hj ho hY (by omega) h₀ h₁ hlarge hbase hrank htail hr' hz'
  have hfirst : Slab z P.left (numbered x) := hx.move hlo hkeep
  have hsecond : Slab z P.right (numbered y) := hy.move (by omega : 97 ≤ P.right) hkeep
  obtain ⟨_,n,hout,hfit',_,hval,_,hf⟩ := finish_run (I := D.input) (l := D.length)
    T ha hb hc hR hZ hi hj ho hY hA hB hN hr hz hroom hsw hfinish
    hdesc (hinit.safe hfit) hfirst hsecond hX hV
  refine ⟨hcode,n,_,.seq hinit hout,hfit',by unfold Pipeline.budget; omega,hval,?_⟩
  intro l hl hh
  apply (hf _ (by omega) ?_).trans (hkeep _ hl)
  rcases hh with h | h
  · exact .inr (.inl h)
  · exact .inr (.inr ((packedPorts_ok i j a b c o R d Y Z e).result.trans h))

end Word3.Stream
