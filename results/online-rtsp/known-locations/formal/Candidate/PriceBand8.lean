import Candidate.OrdinaryInputs
import Candidate.KnownBand8

namespace OnlineRTSP.Deterministic.Columns.B8
set_option maxRecDepth 8192
set_option maxHeartbeats 110000

def fractions2 : Point := quad (0/40) (0/40) (0/40) (30/40)
def cert2 : Four Nat := quad stream0q0 stream0q0 stream0q0 stream0q30
theorem okay2 : ∀ j,Quota false (fractions2 j) (cert2 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q0
  · exact ready0q0
  · exact ready0q0
  · exact ready0q30
theorem prepared2 : Rows (item2.lines req [])
    (bulkSheet false fractions2 knownF knownV cert2) item2.slots :=
  priced_bulk readyF readyV okay2 (by decide +kernel)
theorem settles2 : Supports domain (basis target) req [] item2 :=
  by_pair endpoints prepared2 (by decide +kernel)

def fractions3 : Point := quad (0/40) (0/40) (0/40) (40/40)
def cert3 : Four Nat := quad stream0q0 stream0q0 stream0q0 stream0q40
theorem okay3 : ∀ j,Quota false (fractions3 j) (cert3 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q0
  · exact ready0q0
  · exact ready0q0
  · exact ready0q40
theorem prepared3 : Rows (item3.lines req [])
    (bulkSheet false fractions3 knownF knownV cert3) item3.slots :=
  priced_bulk readyF readyV okay3 (by decide +kernel)
theorem settles3 : Supports domain (basis target) req [] item3 :=
  by_pair endpoints prepared3 (by decide +kernel)

def fractions4 : Point := quad (0/40) (0/40) (12/40) (0/40)
def cert4 : Four Nat := quad stream0q0 stream0q0 stream0q12 stream0q0
theorem okay4 : ∀ j,Quota false (fractions4 j) (cert4 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q0
  · exact ready0q0
  · exact ready0q12
  · exact ready0q0
theorem prepared4 : Rows (item4.lines req [])
    (bulkSheet false fractions4 knownF knownV cert4) item4.slots :=
  priced_bulk readyF readyV okay4 (by decide +kernel)
theorem settles4 : Supports domain (basis target) req [] item4 :=
  by_pair endpoints prepared4 (by decide +kernel)

def fractions5 : Point := quad (0/40) (0/40) (36/40) (0/40)
def cert5 : Four Nat := quad stream0q0 stream0q0 stream0q36 stream0q0
theorem okay5 : ∀ j,Quota false (fractions5 j) (cert5 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q0
  · exact ready0q0
  · exact ready0q36
  · exact ready0q0
theorem prepared5 : Rows (item5.lines req [])
    (bulkSheet false fractions5 knownF knownV cert5) item5.slots :=
  priced_bulk readyF readyV okay5 (by decide +kernel)
theorem settles5 : Supports domain (basis target) req [] item5 :=
  by_pair endpoints prepared5 (by decide +kernel)

def fractions6 : Point := quad (0/40) (10/40) (0/40) (0/40)
def cert6 : Four Nat := quad stream0q0 stream0q10 stream0q0 stream0q0
theorem okay6 : ∀ j,Quota false (fractions6 j) (cert6 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q0
  · exact ready0q10
  · exact ready0q0
  · exact ready0q0
theorem prepared6 : Rows (item6.lines req [])
    (bulkSheet false fractions6 knownF knownV cert6) item6.slots :=
  priced_bulk readyF readyV okay6 (by decide +kernel)
theorem settles6 : Supports domain (basis target) req [] item6 :=
  by_pair endpoints prepared6 (by decide +kernel)

def fractions7 : Point := quad (8/40) (0/40) (0/40) (0/40)
def cert7 : Four Nat := quad stream0q8 stream0q0 stream0q0 stream0q0
theorem okay7 : ∀ j,Quota false (fractions7 j) (cert7 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready0q8
  · exact ready0q0
  · exact ready0q0
  · exact ready0q0
theorem prepared7 : Rows (item7.lines req [])
    (bulkSheet false fractions7 knownF knownV cert7) item7.slots :=
  priced_bulk readyF readyV okay7 (by decide +kernel)
theorem settles7 : Supports domain (basis target) req [] item7 :=
  by_pair endpoints prepared7 (by decide +kernel)

def fractions8 : Point := quad (0/40) (0/40) (0/40) (14/40)
def cert8 : Four Nat := quad stream1q0 stream1q0 stream1q0 stream1q14
theorem okay8 : ∀ j,Quota true (fractions8 j) (cert8 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready1q0
  · exact ready1q0
  · exact ready1q0
  · exact ready1q14
theorem prepared8 : Rows (item8.lines req [])
    (bulkSheet true fractions8 knownF knownV cert8) item8.slots :=
  priced_bulk readyF readyV okay8 (by decide +kernel)
theorem settles8 : Supports domain (basis target) req [] item8 :=
  by_pair endpoints prepared8 (by decide +kernel)

def fractions9 : Point := quad (0/40) (0/40) (14/40) (0/40)
def cert9 : Four Nat := quad stream1q0 stream1q0 stream1q14 stream1q0
theorem okay9 : ∀ j,Quota true (fractions9 j) (cert9 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready1q0
  · exact ready1q0
  · exact ready1q14
  · exact ready1q0
theorem prepared9 : Rows (item9.lines req [])
    (bulkSheet true fractions9 knownF knownV cert9) item9.slots :=
  priced_bulk readyF readyV okay9 (by decide +kernel)
theorem settles9 : Supports domain (basis target) req [] item9 :=
  by_pair endpoints prepared9 (by decide +kernel)

def fractions10 : Point := quad (0/40) (14/40) (0/40) (0/40)
def cert10 : Four Nat := quad stream1q0 stream1q14 stream1q0 stream1q0
theorem okay10 : ∀ j,Quota true (fractions10 j) (cert10 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready1q0
  · exact ready1q14
  · exact ready1q0
  · exact ready1q0
theorem prepared10 : Rows (item10.lines req [])
    (bulkSheet true fractions10 knownF knownV cert10) item10.slots :=
  priced_bulk readyF readyV okay10 (by decide +kernel)
theorem settles10 : Supports domain (basis target) req [] item10 :=
  by_pair endpoints prepared10 (by decide +kernel)

def fractions11 : Point := quad (10/40) (0/40) (0/40) (0/40)
def cert11 : Four Nat := quad stream1q10 stream1q0 stream1q0 stream1q0
theorem okay11 : ∀ j,Quota true (fractions11 j) (cert11 j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ready1q10
  · exact ready1q0
  · exact ready1q0
  · exact ready1q0
theorem prepared11 : Rows (item11.lines req [])
    (bulkSheet true fractions11 knownF knownV cert11) item11.slots :=
  priced_bulk readyF readyV okay11 (by decide +kernel)
theorem settles11 : Supports domain (basis target) req [] item11 :=
  by_pair endpoints prepared11 (by decide +kernel)

theorem covers : ∀ b∈listed,Supports domain (basis target) req [] b := by
  intro b m
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact settles0
  · exact settles1
  · exact settles2
  · exact settles3
  · exact settles4
  · exact settles5
  · exact settles6
  · exact settles7
  · exact settles8
  · exact settles9
  · exact settles10
  · exact settles11
theorem completes : bandTest 0 band8=true := by
  have e := by_rows match_word cash_stop covers actual_word
  change (((selectedCheck domain (basis target) req [] && true) && true) && true)=true
  rw [e];rfl
end OnlineRTSP.Deterministic.Columns.B8
