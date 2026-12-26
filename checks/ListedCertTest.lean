import ATL.Encoding.ListedCertTest

namespace ATL.Encoding.Listed.Certificate.Checks
private def xs : List (List (Fin 4)) := [[1,1,2],[0,2,2],[1,0]]

#guard (test true xs 0 1).out
#guard (test true xs 0 1).cost == 6
#guard !(test true xs 0 0).out
#guard (test true xs 0 0).cost == 13
#guard (test true xs 1 0).out
#guard (test true xs 1 0).cost == 9
#guard (test true xs 2 0).cost == 15
#guard !(test true xs 3 2).out
#guard (test true xs 400 2).cost == 11
#guard (test false xs 400 1).out
#guard (test false xs 400 1).cost == 6
#guard (test false xs 400 0).cost == 18
#guard !(test false xs 0 3).out
#guard (test false xs 0 3).cost == 35
#guard !(test false [[],[]] 0 (0 : Fin 1)).out
#guard (test false [[],[]] 0 (0 : Fin 1)).cost == 8
#guard !(test true [] 0 (0 : Fin 1)).out
#guard (test false [] 0 (0 : Fin 1)).cost == 2

end ATL.Encoding.Listed.Certificate.Checks
