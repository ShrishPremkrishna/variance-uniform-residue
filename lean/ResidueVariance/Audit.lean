import ResidueVariance.Main

/-! Prints the definitions behind the theorems, and their axioms. -/

open ResidueVariance

#check (grid_theorem : GridStatement)
#check (interval_theorem : IntervalStatement)
#print total
#print residue
#print meanCondVar
#print endDist
#print spread
#print Psi
#print Admissible
#print UniformOnGrid
#print UniformOnInterval
#print FairBit
#print GridStatement
#print IntervalStatement
#print axioms grid_theorem
#print axioms interval_theorem
