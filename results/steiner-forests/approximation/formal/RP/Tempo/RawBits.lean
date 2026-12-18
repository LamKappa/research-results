import RP.Tempo.RenderBits
namespace Tempo.Stack
open Port Bin

def collectBit := Cmd.pop data ⨟ Cmd.branch data .one
  (.pop data ⨟ .pop data ⨟ .pop data ⨟ .push rev true)
  (.pop data ⨟ .push rev false)

def collecting := Cmd.loop data .one collectBit

def rawBits := collecting ⨟ .pop data ⨟ perm .top (.loop rev .busy (spend .move))

def reading (l r : Tape) : Store := ⟨(enc l).wire,[],[],r,[]⟩

theorem bit_read (x : Bool) (l r : Tape) :
    Does collectBit (reading (x::l) r) (reading l (x::r)) 10 := by
  cases x
  · exact (Does.byTime (.seq (.pop ..) (.no rfl (.seq (.pop ..) (.push ..))))).enlarge (by decide)
  exact Does.byTime (.seq (.pop ..) (.yes rfl
    (.seq (.pop ..) (.seq (.pop ..) (.seq (.pop ..) (.push ..))))))

theorem read_tape (l r : Tape) :
    Does collecting (reading l r) (reading [] (l.reverse++r)) (11*l.length+1) := by
  induction l generalizing r with
  | nil => exact Does.byTime (.halt rfl)
  | cons a l ih =>
    have ht := (bit_read a l r).yesLoop (ih (a::r)) (i:=data) (g:=.one) rfl
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ht.enlarge (by omega)

theorem return_bits (l : Tape) :
    Does (perm .top (.loop rev .busy (spend .move))) ⟨[],[],[],l.reverse,[]⟩
      (bare l) (7*l.length+1) := by
  have he := (stream .move [] [] [] l.reverse).rename .top
  simp only [List.reverse_reverse,leftOut,rightOut,List.append_nil,List.length_reverse] at he
  exact he

theorem raw (l : Tape) :
    Computes rawBits (enc l).wire l (18*l.length+5) := by
  have he := read_tape l []
  rw [List.append_nil] at he
  have hl : Does (.pop data) (reading [] l.reverse) ⟨[],[],[],l.reverse,[]⟩ 1 :=
    Does.byTime (.pop ..)
  exact (he.next (hl.next (return_bits l))).enlarge (by omega)

theorem raw_after {p : Cmd} {x y : Tape} {t : ℕ}
    (h : Complete p x (enc y).wire t) :
    Complete (p ⨟ rawBits) x y (20*t+6) := by
  have h₁ : y.length ≤ (enc y).wire.length := by
    rw [Cell.length]
    have hh : y.length ≤ (enc y).size := Bin.count _
    omega
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := raw y
  exact ⟨_,ha.seq hb,by omega⟩

end Tempo.Stack
