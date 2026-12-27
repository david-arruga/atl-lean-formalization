import ATL.Complexity.ATSPrintIndexDirectory

/-! Common allowance for the query, state directory, initial
state address, three unary headers and the intervening jumps. -/
namespace ATL.Complexity.ATSPrintIndex.Final

def cost (k p N d steps : Nat) :=
  (steps+1)*(6*k+120)+tableTime k p N N d+20*N+4*(k+p)+30

end ATL.Complexity.ATSPrintIndex.Final
