import BOne.IntervalEmit
import BOne.MapUse

/-! The trie has one record for every left item at every binary
level. A local address contains the common key, a second key used
for exclusions, the level, and the binary prefix at that level. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace BOne.Interval
open Word3 Word3.Ram Finset
variable {d n : ℕ} {f g : Fin n → ℕ}

def address (d a x h b : ℕ) := ((a*2^d+x)*2^d+h)*2^d+b

theorem bounded {a x h b : ℕ}
    (ha : a < 2^d) (hx : x < 2^d) (hh : h ≤ d) (hb : b < 2^d) :
    address d a x h b < 2^(4*d) := by
  have e : 2^(4*d) = 2^d*2^d*2^d*2^d := by
    rw [←pow_add,←pow_add,←pow_add,show 4*d=d+d+d+d by omega]
  rw [e]
  exact Kron.block_lt (Kron.block_lt (Kron.block_lt ha hx)
    (hh.trans_lt Nat.lt_two_pow_self)) hb

theorem unpack {a a' x x' h h' b b' : ℕ} (hx : x < 2^d) (hx' : x' < 2^d)
    (hh : h ≤ d) (hh' : h' ≤ d) (hb : b < 2^d) (hb' : b' < 2^d) :
    address d a x h b = address d a' x' h' b' ↔ a=a' ∧ x=x' ∧ h=h' ∧ b=b' := by
  constructor
  · intro e
    obtain ⟨u,p⟩ := Kron.block_inj hb hb' e
    obtain ⟨v,q⟩ := Kron.block_inj (hh.trans_lt Nat.lt_two_pow_self)
      (hh'.trans_lt Nat.lt_two_pow_self) u
    exact ⟨(Kron.block_inj hx hx' v).1,(Kron.block_inj hx hx' v).2,q,p⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩;rfl

def codes (d : ℕ) (f g : Fin n → ℕ) (z : Fin (n*(d+1))) :=
  let ij := finProdFinEquiv.symm z
  address d (f ij.1) (g ij.1) ij.2.val (node ij.2.val ij.1)

def value (d : ℕ) (f g : Fin n → ℕ) := Dict.total (codes d f g) (fun _ => 1)

theorem node_lt (i : Fin n) (k : ℕ) (h : n ≤ 2^d) : node k i < 2^d :=
  (Nat.div_le_self ..).trans_lt (i.isLt.trans_le h)

theorem result (h : n ≤ 2^d) (hg : ∀ i, g i < 2^d)
    (a x k b : ℕ) (hx : x < 2^d) (hk : k ≤ d) (hb : b < 2^d) :
    value d f g (address d a x k b) =
      (mass (fun i => f i=a ∧ g i=x) k b : ℤ) := by
  rw [value,Dict.total,←Equiv.sum_comp (finProdFinEquiv (m:=n) (n:=d+1)),Fintype.sum_prod_type]
  let z : Fin (d+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hit (i : Fin n) (j : Fin (d+1)) :
      codes d f g (finProdFinEquiv (i,j)) = address d a x k b ↔
        f i=a ∧ g i=x ∧ j.val=k ∧ node j.val i=b := by
    simp only [codes,Equiv.symm_apply_apply]
    exact unpack (hg i) hx (Nat.le_of_lt_succ j.isLt) hk (node_lt i _ h) hb
  have e : (mass (fun i => f i=a ∧ g i=x) k b : ℤ) =
      ∑ i : Fin n, if f i=a ∧ g i=x ∧ node k i=b then (1:ℤ) else 0 := by
    rw [←sum_filter,sum_const,mass,group,population,filter_filter]
    simp [and_assoc]
  rw [e]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single z]
  · simp only [hit,z,true_and]
  · intro j _ ne
    apply ite_eq_right
    exact fun t => ne (Fin.ext ((hit i j).mp t).2.2.1)
  · simp

end BOne.Interval
