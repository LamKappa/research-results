import RP.SF167.TimeBelow
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket

open Road

theorem remainder {n k a r : ℕ} (ha : a<k) (hn : n≤r) :
    (∃ y ∈ (r::List.range r).toFinset,n=a+k*y) ↔ n%k=a := by
  constructor
  · rintro ⟨y,_,rfl⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  intro e
  refine ⟨n/k,?_,by rw [← e,Nat.mod_add_div]⟩
  have := (Nat.div_le_self n k).trans hn
  rw [List.mem_toFinset,List.mem_cons,List.mem_range]
  omega

theorem Ready.remainder {l n : I → ℕ} {k : ℕ} {a : I → Fin k}
    (hl : Ready m x (fun i => List.range (l i))) (hn : Ready m x n)
    (ha : Ready m x a) (he : ∀ i,n i≤l i) : Judge m x (fun i => n i%k=(a i).val) := by
  have hs := ((hl.length.change fun _ => List.length_range).cons hl).toSet
  exact (hs.anyOf (fun i y => n i=(a i).val+k*y)
    (fun ⦃_ _ _⦄ r _ hy _ => (hn.via r).eq ((ha.value.via r).addNat
      ((Ready.fixed _ _ k).mulNat hy)))).iff fun i => Tempo.remainder (a i).isLt (he i)

theorem Ready.keys (hm : Ready m x M) :
    Ready m x (fun i => (univ : Finset (Bucket.key (M i)))) :=
  hm.members.universeProd (Ready.fixed _ _ (univ:Finset (Fin Bucket.shifts)))

theorem Ready.names (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial)
    {k : ∀ i,Bucket.key (M i)} (hk : Ready m x k) :
    Ready m x (fun i => Bucket.names (Y i) (M i)
      (Dispatch.labels C (Y i) (M i).card (M i)) (k i)) := by
  have h := hy.atValue hk.proj1.coerce
  apply hm.keep
  intro J j y r a ha _
  have ht := (hm.via r).label (hy.via r) C ha
  refine ((hy r a ha).ratLe (h.via r)).and
    (Ready.remainder ((hm.serial.range.via r).change (fun _ => congrArg List.range
      (length_serial _))) ht (hk.proj2.via r) ?_).neg
  intro i
  rw [← earns]
  exact (score_le ..).trans (trail_length ..).le

end Tempo
