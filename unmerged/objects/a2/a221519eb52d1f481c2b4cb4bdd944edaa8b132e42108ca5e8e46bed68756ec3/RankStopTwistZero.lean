import Q484.HeightFull.TwistComplex

namespace Q484.Height
variable {I J : Type}

theorem rankStopNormalizedZero (row col : J → I) (ε : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ) :
    markNormalized row col ε 1 U v z 0 0 = markNormalized row col 1 1 U v z 0 0 := by
  funext i
  cases i <;> simp [markNormalized, markCentral, markDet]

theorem rankStopTwistZero (row col : J → I) (ε : ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ) :
    twistStoppedVector row col ε Ω B γ 0 = twistStoppedVector row col 1 Ω B γ 0 :=
  rankStopNormalizedZero row col ε Ω.adjugate
    (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ + 0)

#print axioms rankStopNormalizedZero
#print axioms rankStopTwistZero
end Q484.Height
