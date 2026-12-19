import Q484.HeightFull.AbscissaPoint
import Q484.Crystal.PlaneVanish
import Q484.Crystal.ClearedVanish
namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Filter MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (τ : K →+* ℂ)
    (f : AddMonoid.End E.Point) (P Q : Bool → MvPolynomial Bool K)
    (h : ∀ᶠ x in cofinite, onGraph E P Q x (f x))
include h

theorem rankMilneClear :
    ∀ᶠ x in cofinite, onGraph (E.map τ).toAffine (MvPolynomial.map τ ∘ P)
      (MvPolynomial.map τ ∘ Q) (abscissaPoint E τ x) (abscissaPoint E τ (f x)) := by
  have coord (x : E.Point) : affineCoords (E.map τ).toAffine (abscissaPoint E τ x) =
      τ ∘ affineCoords E x := by
    funext i
    cases x with
    | zero => exact (map_zero τ).symm
    | some a b he => cases i <;> rfl
  have ev (x : Bool → K) (T : MvPolynomial Bool K) :
      τ (eval x T) = eval (τ ∘ x) (MvPolynomial.map τ T) := by
    rw [eval_map,← eval₂_comp]
  have aff (x : E.Point) (hx : x ∈ affineOpen E) :
      abscissaPoint E τ x ∈ affineOpen (E.map τ).toAffine :=
    (map_ne_zero_iff _ (abscissaPoint_injective E τ)).mpr hx
  filter_upwards [h] with x hx
  refine ⟨aff x hx.1,fun i => ?_,aff _ hx.2.2.1,fun i => ?_⟩
  · rw [coord,Function.comp_apply,← ev]
    exact (map_ne_zero_iff _ τ.injective).mpr (hx.2.1 i)
  · rw [coord,coord]
    simp only [Function.comp_apply,← ev,hx.2.2.2 i,map_div₀]

theorem rankMilneClearDvd :
    planeEquation (E.map τ) ∣ planeCleared (E.map τ)
      (MvPolynomial.map τ (P false)) (MvPolynomial.map τ (Q false))
      (MvPolynomial.map τ (P true)) (MvPolynomial.map τ (Q true)) := by
  rw [← planeEquation_map,← planeCleared_map]
  apply map_dvd
  apply plane_dvd_cofinite
  filter_upwards [h] with x hx
  exact planeCleared_of_onGraph E P Q hx

theorem rankMilneClearNz :
    ∀ i, ∃ z ∈ affineOpen (E.map τ).toAffine,
      eval (affineCoords (E.map τ).toAffine z) (MvPolynomial.map τ (Q i)) ≠ 0 := by
  letI : Infinite E.Point := infinite_affine_points E
  obtain ⟨x,hx⟩ := (rankMilneClear E τ f P Q h).exists
  exact fun i => ⟨_,hx.1,hx.2.1 i⟩
#print axioms rankMilneClear
#print axioms rankMilneClearDvd
#print axioms rankMilneClearNz
end Q484.HeightFull
