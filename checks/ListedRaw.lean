import ATL.Encoding.ListedRaw

namespace ATL.Encoding.Listed.Raw
#guard x.compile.map modelCheck == some true
#guard x.reports.all Row.Report.ok
#guard (row 0).moves 0 == [[0,1]]
#guard (row 1).moves 0 == [[0,1]]
#guard (row 0).moves 1 == [[0]]
#guard (row 1).moves 1 == [[0]]
#guard (resolve (q:=2) [[0,1],[0]]).1 == some 0
#guard (resolve (q:=2) [[0,1]]).1 == none
end ATL.Encoding.Listed.Raw
