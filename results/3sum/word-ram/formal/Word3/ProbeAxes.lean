import Word3.ProbeScreen
import Word3.Sizing

/-! Concrete high and band shapes. Conversion only reindexes coordinates
of finite vector spaces. Key packing flattens the same coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit

abbrev Full (p k a : ℕ) := Hi (Fin a) (HeaderSpace p k) (SourceEnd p k)
abbrev BandAll (p k a : ℕ) := Band (Fin a) (TagSpace p k) (DirectEnd p k)
def directRows (p m a : ℕ) := Scale.len p m Scale.S * a
def highRows (p m a : ℕ) := Scale.prefixRows p m * a
def lowRows (p m a : ℕ) := Scale.bandRows p m * a

variable (p : ℕ)

def parts (u v : ℕ) : Direct p (u+v) ≃+ (Direct p u × Direct p v) where
  toEquiv := (Fin.appendEquiv u v).symm
  map_add' _ _ := rfl

def group (a u : ℕ) : Direct p (a*u) ≃+ (Fin a → Direct p u) where
  toFun f i j := f (finProdFinEquiv (i,j))
  invFun x z := x (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  left_inv f := by
    funext z
    exact congrArg f ((finProdFinEquiv (m:=a) (n:=u)).apply_symm_apply z)
  right_inv x := by
    funext i j
    simp
  map_add' _ _ := rfl

def grouped (a u v : ℕ) :
    Direct p (a*(u+v)) ≃+ (Fin a → Direct p u × Direct p v) where
  toFun f i := parts p u v (group p a (u+v) f i)
  invFun x := (group p a (u+v)).symm (fun i => (parts p u v).symm (x i))
  left_inv f := by simp
  right_inv x := by simp
  map_add' _ _ := rfl

def highMap (m a : ℕ) :
    Direct p (highRows p m a) ≃+ (Direct p (directRows p m a) × Full p (25*m) a) := by
  have he : highRows p m a = directRows p m a +
      a * (Nat.clog p (2^(242560*(25*m))) + Nat.clog p (2^(71104*(25*m)))) := by
    unfold highRows directRows Scale.prefixRows Scale.len
    rw [show 242560*(25*m) = Scale.Head*m by unfold Scale.Head;ring,
        show 71104*(25*m) = Scale.End*m by unfold Scale.End;ring]
    ring
  rw [he]
  exact (parts _ _ _).trans ((AddEquiv.refl _).prodCongr (grouped _ _ _ _))

def bandMap (m a : ℕ) : Direct p (lowRows p m a) ≃+ BandAll p (25*m) a := by
  have he : lowRows p m a =
      a * (Nat.clog p (2^(39328*(25*m))) + Nat.clog p (2^(143200*(25*m)))) := by
    unfold lowRows Scale.bandRows Scale.len
    rw [show 39328*(25*m) = Scale.Tag*m by unfold Scale.Tag;ring,
        show 143200*(25*m) = Scale.Rest*m by unfold Scale.Rest;ring]
    ring
  rw [he]
  exact grouped _ _ _ _

def split (m a : ℕ) : Split p (highRows p m a) (lowRows p m a) (directRows p m a)
    (Full p (25*m) a) (BandAll p (25*m) a) := ⟨highMap p m a,bandMap p m a⟩

def slotIndex : Fin 4 ≃ Slot := (Fintype.equivFinOfCardEq card_slot).symm

variable [NeZero p]

def directCode (d : ℕ) : Codec (Direct p d) := Codec.vec d (Codec.digit p)
def sliceCode (u : ℕ) : Codec (Slice p u) := directCode p (Nat.clog p (2^u))
def fullCode (k a : ℕ) : Codec (Full p k a) :=
  Codec.vec a ((sliceCode p (242560*k)).pair (sliceCode p (71104*k)))
def bandCode (k a : ℕ) : Codec (BandAll p k a) :=
  Codec.vec a ((sliceCode p (39328*k)).pair (sliceCode p (143200*k)))

def rightCode (d k a : ℕ) : Codec (Direct p d × Phys.Inter (Fin a) (Groups k)) :=
  (directCode p d).pair (Codec.bit.pair (Codec.bit.pair (Codec.vec a
    (Codec.vec (192632*k) (Codec.axis slotIndex Codec.bit)))))

def leftCode (d k a v : ℕ) :
    Codec (Entry (Direct p d) (Full p k a) (BandAll p k a) (Rank.Dig p v)) :=
  ((directCode p d).pair (fullCode p k a)).pair ((bandCode p k a).pair (directCode p v))

theorem direct_radix (d : ℕ) : (directCode p d).radix = p^d := rfl

theorem right_radix (d k a : ℕ) :
    (rightCode p d k a).radix = p^d * (2 * (2 * ((2^4)^(192632*k))^a)) := rfl

theorem left_radix (m a v : ℕ) :
    (leftCode p (directRows p m a) (25*m) a v).radix =
      p^(highRows p m a + lowRows p m a + v) := by
  let r := Nat.clog p (2^(242560*(25*m)))
  let w := Nat.clog p (2^(71104*(25*m)))
  let u := Nat.clog p (2^(39328*(25*m)))
  let b := Nat.clog p (2^(143200*(25*m)))
  change (p^(directRows p m a) * (p^r * p^w)^a) * ((p^u * p^b)^a * p^v) = _
  simp only [←pow_add,←pow_mul]
  congr 1
  unfold highRows lowRows directRows Scale.prefixRows Scale.bandRows Scale.len
  dsimp only [r,w,u,b]
  rw [show 242560*(25*m) = Scale.Head*m by unfold Scale.Head;ring,
      show 71104*(25*m) = Scale.End*m by unfold Scale.End;ring,
      show 39328*(25*m) = Scale.Tag*m by unfold Scale.Tag;ring,
      show 143200*(25*m) = Scale.Rest*m by unfold Scale.Rest;ring]
  ring

end Word3.Probe.Axes
