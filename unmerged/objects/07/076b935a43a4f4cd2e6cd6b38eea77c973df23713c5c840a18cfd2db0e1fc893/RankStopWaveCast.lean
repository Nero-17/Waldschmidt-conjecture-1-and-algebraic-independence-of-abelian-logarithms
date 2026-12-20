import Q484.HeightFull.RankStopActualWaveRead
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Main
open scoped Classical

theorem rankStopWaveColumns {I : Type} (mult : ℕ) (z t : I → ℂ) :
    twistLiftColumns (fun i => mult • z i) (fun i => mult • t i) =
      mult • twistLiftColumns z t := by
  funext i j
  fin_cases j <;> rfl

theorem rankStopWaveVector {I J : Type} (row col : J → I) (mult : ℕ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (gamma : J → ℂ) :
    let bb := twistLiftColumns (fun i => mult • z i) (fun i => mult • t i)
    twistStoppedVector row col 1 Ω bb (mult • gamma) 0 =
      markNormalized row col 1 1 Ω.adjugate
        (fun i => (twistV Ω bb i 0, twistV Ω bb i 1)) (-(mult • gamma) + 0) 0 0 := by
  rfl

theorem rankStopWaveDimension {I J : Type} [Fintype (Col I J)] (r : ℕ) :
    Fintype.card (MarkWord I J (2*r)) = Fintype.card (Col I J) ^ (2*r) := by
  simp only [MarkWord,Fintype.card_fun,Fintype.card_fin]

theorem rankStopWaveCast (D : WeierstrassCurve.Affine ℤ) (L : Type) [Field L] [NumberField L] :
    let M := WeierstrassCurve.map D (Int.castRingHom L)
    algebraMap ℚ L ((D.c₄ : ℚ)/12) = M.c₄/12 ∧
    algebraMap ℚ L ((D.c₆ : ℚ)/216) = M.c₆/216 := by
  intro M
  unfold M
  rw [WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₆]
  simp

#print axioms rankStopWaveColumns
#print axioms rankStopWaveVector
#print axioms rankStopWaveDimension
#print axioms rankStopWaveCast
end Q484.Height
