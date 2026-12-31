import BOne.Replay
import BOne.GridAll

/-! B1 standalone grid lemma alongside the unchanged main Word RAM result. The input rank and all eight fields, alignment, outputs, word bound and costs have been traced. -/
#check BOne.GridLemma.row_bound
#check BOne.Verified.grid_exists
#check BOne.GridLemma.Grid.transfer
#print axioms BOne.GridLemma.attain
#print axioms BOne.GridLemma.grid_min
#print axioms BOne.GridLemma.attain_large
#print axioms BOne.GridLemma.all_depths
#print axioms BOne.GridLemma.symbol_size
#print axioms BOne.GridLemma.slots_eq
#print axioms BOne.GridLemma.site_left
#print axioms BOne.GridLemma.site_right
#print axioms BOne.GridLemma.read
#print axioms BOne.GridLemma.installed
#print axioms BOne.GridLemma.power_id
#print axioms BOne.GridLemma.letters
#print axioms BOne.GridLemma.units
#print axioms BOne.GridLemma.of_plan
#print axioms BOne.GridLemma.far
#print axioms BOne.GridLemma.general
#print axioms BOne.GridLemma.realized
#print axioms BOne.GridLemma.code_bound
#print axioms BOne.GridLemma.row_bound
#print axioms BOne.Verified.grid
#print axioms BOne.Verified.grid_exists
#print axioms BOne.GridLemma.Grid.lower
#print axioms BOne.GridLemma.Grid.enough
#print axioms BOne.GridLemma.Grid.short
#print axioms BOne.GridLemma.Grid.free
#print axioms BOne.GridLemma.Grid.size_read
#print axioms BOne.GridLemma.Grid.N_read
#print axioms BOne.GridLemma.Grid.read_row
#print axioms BOne.GridLemma.Grid.read_color
#print axioms BOne.GridLemma.Grid.readable
#print axioms BOne.GridLemma.Grid.range
#print axioms BOne.GridLemma.Grid.high
#print axioms BOne.GridLemma.Grid.bpos
#print axioms BOne.GridLemma.Grid.covered
#print axioms BOne.GridLemma.Grid.words_le
#print axioms BOne.GridLemma.Grid.output_le
#print axioms BOne.GridLemma.Grid.bounded
#print axioms BOne.GridLemma.Grid.budget_large
#print axioms BOne.GridLemma.Grid.exponent_gap
#print axioms BOne.GridLemma.Grid.exact_cells
#print axioms BOne.GridLemma.Grid.exact_card
#print axioms BOne.GridLemma.Grid.compile
#print axioms BOne.GridLemma.Grid.input_size
#print axioms BOne.GridLemma.Grid.boot
#print axioms BOne.GridLemma.Grid.input_digits
#print axioms BOne.GridLemma.Grid.log_fee
#print axioms BOne.GridLemma.Grid.steps
#print axioms BOne.GridLemma.Grid.paid
#print axioms BOne.GridLemma.Grid.transfer
