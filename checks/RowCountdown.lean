import ATL.Complexity.RowBank

/-! The three compatibility results now live in the library. -/
namespace RowCountdown
open ATL.Complexity
export RowBank (interval supplied layout shifted compatible)
#print axioms ATL.Complexity.RowBank.layout
#print axioms ATL.Complexity.RowBank.shifted
#print axioms ATL.Complexity.RowBank.compatible
end RowCountdown
