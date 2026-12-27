import Candidate.Offline2087.RBridge

/-! Upper approximations for closed constraints, and a finite diagonal
subsequence argument. These lemmas are only for the real version of
Appendix C. The routing program uses rational data throughout. -/
namespace Offline2087.Completion
def tiny (n : Nat) : Rat := 1/((n:Rat)+1)

theorem tiny_product (n : Nat) : tiny n*((n:Rat)+1)=1 :=
  Rat.div_mul_cancel (by have := Rat.natCast_nonneg (a:=n);grind)
theorem tiny_positive (n : Nat) : 0<tiny n := by
  have := Rat.natCast_nonneg (a:=n)
  exact (Rat.mul_pos_iff_of_pos_right (show 0<(n:Rat)+1 by grind)).mp
    (by rw [tiny_product];decide)

theorem tiny_late (d : Rat) (p : 0<d) :
    ∃ N, ∀ n ≥ N, tiny n ≤ d := by
  let r := 1/d
  refine ⟨r.floor.toNat,fun n hn => ?_⟩
  have b : r.floor ≤ (n:Int) := by omega
  have t := Rat.lt_floor_add_one r
  rw [Rat.intCast_add,Rat.intCast_one] at t
  have u := Rat.intCast_le_intCast.mpr b
  rw [Rat.intCast_natCast] at u
  have a : r ≤ (n:Rat)+1 := by grind
  have q := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  have h : r*d=1 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  apply Rat.le_of_mul_le_mul_right _ (show 0<(n:Rat)+1 by
    have := Rat.natCast_nonneg (a:=n);grind)
  rw [tiny_product];grind

/-- The ordinary closed order can be checked on any cofinal choice of
indices, even ones that are not strictly increasing. -/
theorem cofinal {s t : Nat → Rat} {x y : R} (a : Tracks s x) (b : Tracks t y)
    (h : ∀ N, ∃ n≥N, s n≤t n) : x≤y := by
  obtain ⟨u,p,rfl⟩ := a
  obtain ⟨v,q,rfl⟩ := b
  apply order.mpr
  intro d e
  obtain ⟨i,w⟩ := u.regular (d/2) (by grind)
  obtain ⟨j,z⟩ := v.regular (d/2) (by grind)
  obtain ⟨k,t₀,t₁⟩ := h (max i j)
  rw [←p,←q] at t₁
  refine ⟨max i j,fun n m => ?_⟩
  have := w n (by omega) k (by omega)
  have := z k (by omega) n (by omega)
  grind

theorem Tracks.thin {s : Nat → Rat} {x : R} (a : Tracks s x)
    {f : Nat → Nat} (h : ∀ n, n≤f n) :
    Tracks (fun n => s (f n)) x := by
  obtain ⟨u,w,rfl⟩ := a
  have j : ∀ d : Rat, 0<d → ∃ N, ∀ n≥N, ∀ m≥N, u.val (f n)≤u.val (f m)+d := by
    intro d p
    obtain ⟨k,b⟩ := u.regular d p
    exact ⟨k,fun n l m r => b _ (Nat.le_trans l (h n)) _ (Nat.le_trans r (h m))⟩
  let v : Seq := ⟨fun n => u.val (f n),j⟩
  refine ⟨v,fun n => w (f n),sound.mpr ⟨?_,?_⟩⟩
  · intro d p
    obtain ⟨k,b⟩ := u.regular d p
    exact ⟨k,fun n l => b _ (Nat.le_trans l (h n)) _ l⟩
  · intro d p
    obtain ⟨k,b⟩ := u.regular d p
    exact ⟨k,fun n l => b _ l _ (Nat.le_trans l (h n))⟩

theorem tiny_zero : Tracks tiny (embed 0) := by
  have t : ∀ d : Rat, 0<d → ∃ k, ∀ n≥k, ∀ m≥k, tiny n≤tiny m+d := by
    intro d p
    obtain ⟨k,b⟩ := tiny_late d p
    exact ⟨k,fun n l m _ => by have := b n l;have := tiny_positive m;grind⟩
  let a : Seq := ⟨tiny,t⟩
  refine ⟨a,fun _ => rfl,sound.mpr ⟨?_,?_⟩⟩
  · intro d p
    obtain ⟨k,b⟩ := tiny_late d p
    exact ⟨k,fun n l => by change tiny n≤0+d;rw [Rat.zero_add];exact b n l⟩
  · exact below.point (fun n => Rat.le_of_lt (tiny_positive n))

theorem add_zero (x : R) : x+embed 0=x := by
  obtain ⟨u,rfl⟩ := represent x
  exact (((follows u).add (fixed 0)).congr (fun n => Rat.add_zero _)).same_limit (follows u)

theorem rational_majorants (x : R) :
    ∃ s, Tracks s x ∧ ∀ n, x≤embed (s n) := by
  obtain ⟨u,rfl⟩ := represent x
  let k (n : Nat) := Classical.choose (u.regular _ (tiny_positive n))
  let f (n : Nat) := n+k n
  have u' := ((follows u).thin (f:=f) (by intro n;unfold f;omega)).add tiny_zero
  rw [add_zero] at u'
  refine ⟨_,u',fun n => ?_⟩
  apply order.mpr
  intro e pos
  have b := Classical.choose_spec (u.regular _ (tiny_positive n))
  refine ⟨k n,fun m l => ?_⟩
  have p : u.val m ≤ u.val (f n)+tiny n := b _ l _ (show k n≤f n by unfold f;omega)
  change u.val m≤u.val (f n)+tiny n+e
  grind
end Offline2087.Completion
