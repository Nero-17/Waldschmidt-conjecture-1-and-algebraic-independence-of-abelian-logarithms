import JPackFlexEndpoints
import JPackFlexUniform
namespace Q484.N28
open Q484.Crystal WeierstrassCurve.Affine

theorem algebraic_flex_endpoints {L K : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] (ι : L →+* K)
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a₀ e₀ : L) (ha₀ : a₀ ≠ 0) (ha₁ : a₀ ≠ 1)
    (hj : ‖256*(1-ι a₀+(ι a₀)^2)^3/((ι a₀)^2*(ι a₀-1)^2)‖ ≤ 1) :
    ∃ r₀ s₀ t₀ u₀ : L,
      (∃ h : (legendreShiftModel a₀).toAffine.Nonsingular r₀ t₀,
        (Point.some r₀ t₀ h : (legendreShiftModel a₀).toAffine.Point) ≠ 0 ∧
        (3 : ℕ) • (Point.some r₀ t₀ h : (legendreShiftModel a₀).toAffine.Point) = 0) ∧
      FlexUniform (ι a₀) (ι e₀) (ι u₀) (ι r₀) (ι s₀) (ι t₀) ∧
      ∀ z : L, ∃ A Z H : Matrix (Fin 2) (Fin 2) L,
        A.det = 1 ∧ Z.det = 1 ∧ H.det = 1 ∧
        A.map ι = flexBasis (ι u₀) (ι a₀) ∧ Z.map ι = flexBasis (ι u₀) (ι z) ∧
        H.map ι = !![1,0;ι e₀,1] := by
  obtain ⟨r,s,t,u,hpoint,huniform⟩ := algebraic_flex_uniform ι ultra hp a₀ e₀ ha₀ ha₁ hj
  refine ⟨r,s,t,u,hpoint,huniform,?_⟩
  obtain ⟨_,_,_,_,ρ,_,_,_,hρ,hall⟩ := huniform
  have hd := (hall (ι a₀) (by simpa using hρ)).1.2.2.2.2
  have hu : u ≠ 0 := by
    intro he
    simp [longDisc,he] at hd
  exact fun z => flex_endpoints ι u a₀ z e₀ hu

end Q484.N28
