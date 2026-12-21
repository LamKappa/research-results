import Word3.ResolveLive

/-! Each rejected key has at most one possible complementary value.
    A rejected right key is paired only with a surviving left key. -/
set_option autoImplicit false
namespace Word3.Resolve
open Word3.Ram Carry Accounting Labels Witness Readback Collision

variable {x : Instance} {p d h l b off n κ g : ℕ}

def record (x : Instance) (r : Pair) : Summary :=
  ⟨(countWeight x r,valueWeight x r),some (Select.getRef x r)⟩

def blank : Summary := ⟨(0,0),none⟩

def keep (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l)
    (z : Bool) (r : Pair) :=
  possible x T z r && decide (good b off (x.C j) q r)

def contribution (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l)
    (z : Bool) (r : Pair) :=
  if keep x b off q j T z r then record x r else blank

def direct (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l)
    (z : Bool) :=
  let rs := candidates x T (x.C j) z
  Summary.merge (fun i : Fin rs.length => contribution x b off q j T z (rs.get i))

variable {q : Pattern d} {j : Fin x.c} {T : Tags p h l} {z : Bool}

theorem blank_sound : Sound x j blank := by
  constructor <;> simp [blank]

theorem record_sound {r : Pair} (hx : Admissible x n κ g) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) (hv : Witness.Valid x b (n^κ) (x.C j) q r) :
    Sound x j (record x r) := by
  have hp := count_pos hv.1
  refine ⟨hp.le,iff_of_true rfl hp,?_⟩
  intro v he
  have e : Select.getRef x r = v := Option.some.inj he
  subst v
  exact original hx hb hs hv

theorem direct_sound (hx : Admissible x n κ g) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) :
    Sound x j (direct x b (n^κ) q j T z) := by
  apply Sound.merge
  intro i
  unfold contribution
  split
  · rename_i hk
    have hm := List.mem_filter.mpr ⟨List.get_mem (candidates x T (x.C j) z) i,hk⟩
    obtain ⟨hr,hg⟩ := (found_iff hx hb hs j T q z _).mp hm
    exact record_sound hx hb hs ⟨Readback.sub x T (x.C j) _ hr,hg⟩
  exact blank_sound

theorem sum_get {A : Type} (xs : List A) (test : A → Bool) (f : A → ℤ) :
    (∑ i : Fin xs.length, if test (xs.get i) then f (xs.get i) else 0) =
      ((xs.filter test).map f).sum := by
  have h (ys : List A) :
      (ys.map (fun a => if test a then f a else 0)).sum = ((ys.filter test).map f).sum := by
    induction ys with
    | nil => simp
    | cons a ys ih => cases e : test a <;> simp [e,ih]
  rw [←h,←List.sum_ofFn]
  apply congrArg List.sum
  have he := congrArg (List.map (fun a => if test a then f a else 0)) (List.ofFn_get xs)
  rwa [List.map_ofFn] at he

theorem direct_read :
    (direct x b off q j T z).total = Collision.read x T b off (x.C j) q z := by
  apply Prod.ext
  · simp only [direct,Summary.merge,Prod.fst_sum,contribution,apply_ite Summary.total,
      apply_ite Prod.fst,record,blank]
    exact sum_get (candidates x T (x.C j) z) (keep x b off q j T z) (countWeight x)
  · simp only [direct,Summary.merge,Prod.snd_sum,contribution,apply_ite Summary.total,
      apply_ite Prod.snd,record,blank]
    exact sum_get (candidates x T (x.C j) z) (keep x b off q j T z) (valueWeight x)

end Word3.Resolve
