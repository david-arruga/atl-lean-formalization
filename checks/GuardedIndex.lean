import ATL.Encoding.GuardedIndexGame
import ATL.Encoding.GuardedNeedle

namespace ATL.Encoding.Guarded.Sparse.IndexTests
open Needle Listed.Forward

private def mixed : Menu := ⟨[7,3,11],by decide,by decide⟩
private def direct := Index.direct mixed

#guard direct.length.val == 3
#guard direct.table[3]?.join == some 1
#guard direct.table[11]?.join == some 2
#guard direct.table[5]?.join == none
#guard direct.table[500]?.join == none

private def precompute (x : Source) : Index.Supply x := fun s a => Index.direct ((x.rows s).moves a)
private def price (m : Menu) := (Index.number (precompute (exampleGame 5 m))).cost
private def priceList (m : Menu) := (number (exampleGame 5 m)).cost
private def bytes (x : Source) := (Compression.normalize (Index.number (precompute x)).out).out.write.out
private def m : Menu := ⟨[7,3,0],by decide,by decide⟩
private def short : Menu := ⟨[0],by decide,by decide⟩

#guard price mixed == price m
#guard price short == price m
#guard priceList mixed > priceList short
#guard bytes (exampleGame 5 short) != bytes (exampleGame 5 mixed)
#guard bytes (exampleGame 5 m) ==
  (Compression.normalize (number (exampleGame 5 m)).out).out.write.out
#guard (Bare.readGame (bytes (exampleGame 5 mixed))).isSome
#guard (Bare.readGame (bytes (exampleGame 5 m))).isSome

end ATL.Encoding.Guarded.Sparse.IndexTests
