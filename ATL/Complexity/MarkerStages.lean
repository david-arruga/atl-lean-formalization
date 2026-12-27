import ATL.Complexity.MarkerCascade

/-! Every EXPTIME language admits a correct three-stage reduction to one-letter ATL with an explicit polynomial total time bound. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open HardWriter

theorem stages {k : Nat} (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a m b l c, ∃ A : Transducer n a, ∃ B : Transducer m b, ∃ C : Transducer l c,
      ∃ e : Nat, ∀ w, ∃ u v z i j r,
        Run A w u i ∧ Run B u v j ∧ Run C v z r ∧
        i+j+r+u.length+v.length ≤ (w.length+2)^e ∧ (language k z ↔ L w) := by
  obtain ⟨f,⟨n,a,A,d,g⟩,s⟩ := SerialHardness.hard L h
  obtain ⟨m,b,B,t,p⟩ := Marker.timed
  obtain ⟨l,c,C,y,q⟩ := Serial.wide_timed k
  refine ⟨n,a,m,b,l,c,A,B,C,d+(d+2)*t+((d+2)*t+2)*y+3,fun w => ?_⟩
  obtain ⟨i,u,a₁⟩ := g w
  obtain ⟨j,v,b⟩ := p (f w)
  obtain ⟨r,z,a⟩ := q (Marker.writer (f w))
  refine ⟨f w,Marker.writer (f w),_,i,j,r,a₁,b,a,?_,?_⟩
  · exact bill _ u (limit (T:=A) a₁) v (limit (T:=B) b) z
  · rw [transferOne pos,Marker.correctness,s]

end Single

end ATL.Complexity.Marker
