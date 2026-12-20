import Q484.Signed.DirectionACRatio
import Q484.SignedFull.KatoInitialCross39
namespace Q484.Signed
open PowerSeries
open scoped Matrix
set_option maxHeartbeats 1800000 in
theorem katoRegCross40 {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (q : ι → L) (H : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q H))
    (Y : Fin 2 → PowerSeries L) (A : Matrix (Fin 2) (Fin 2) (PowerSeries L)) (r : ℕ)
    (P b α β t : K) (s x y : L) (ρ : Fin 2 → L)
    (hp : P ≠ 0) (hu : P - (b - 1)^2 ≠ 0) (hw : 2 - b ≠ 0)
    (hdet : P + 1 - b ≠ 0) (hβ : β ≠ 0) (ht : t ≠ 0) (hn : s ≠ 0)
    (he : ∀ i, algebraMap K L b * ρ i - algebraMap K L P * ρ i ^ 2 = 1)
    (hne : ρ 0 ≠ ρ 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L b)] *
        (!![algebraMap K L b, algebraMap K L P; -1, 0])⁻¹) *ᵥ ![1, -ρ j])
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c)
    (lead : ∀ j, signedRowCoeff r Y 0 + ρ j * signedRowCoeff r Y 1 =
      s * ((1 - ρ j) ^ 2 * (x + ρ j * y))) :
    ∀ i, (signedRowCoeff r Y 0 + ρ 0 * signedRowCoeff r Y 1) * constantCoeff (A i 1) ≠
      (signedRowCoeff r Y 0 + ρ 1 * signedRowCoeff r Y 1) * constantCoeff (A i 0) := by
  have rootLead (j : Fin 2) : coeff r (acRootSeries ρ Y j) =
      s * ((1 - ρ j) ^ 2 * (x + ρ j * y)) :=
    (acRootSeriesCoeff ρ Y r j).trans (lead j)
  obtain ⟨hA', hD, a, h₀, h₁, leading⟩ := signed_ac_inputs q H A (acRootSeries ρ Y) r
    P b α β t s x y ρ hp hu hw hdet hβ he hne hA pair rootLead
  have hratio : Transcendental K (a 0 / a 1) := by
    rw [h₀, h₁, mul_div_mul_left _ _ hn]
    exact (signed_regulators_of_marked (A := α) q H hi hu hw hβ hD ht).2
  have hnz : a 0 / a 1 ≠ 0 := by
    intro e
    apply hratio
    rw [e]
    exact isAlgebraic_zero
  have ha₀ : a 0 ≠ 0 := fun e => hnz (by rw [e, zero_div])
  have ha₁ : a 1 ≠ 0 := fun e => hnz (by rw [e, div_zero])
  have row (j : Fin 2) : signedRowCoeff r Y 0 + ρ j * signedRowCoeff r Y 1 =
      a 0 * constantCoeff (A 0 j) + a 1 * constantCoeff (A 1 j) := by
    rw [← acRootSeriesCoeff ρ Y r j, leading]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [Matrix.det_fin_two] at hA'
  simp only [Matrix.map_apply] at hA'
  intro i e
  rw [row 0, row 1] at e
  fin_cases i
  · apply mul_ne_zero ha₁ hA'
    change (a 0 * constantCoeff (A 0 0) + a 1 * constantCoeff (A 1 0)) * constantCoeff (A 0 1) =
      (a 0 * constantCoeff (A 0 1) + a 1 * constantCoeff (A 1 1)) * constantCoeff (A 0 0) at e
    linear_combination -e
  · apply mul_ne_zero ha₀ hA'
    change (a 0 * constantCoeff (A 0 0) + a 1 * constantCoeff (A 1 0)) * constantCoeff (A 1 1) =
      (a 0 * constantCoeff (A 0 1) + a 1 * constantCoeff (A 1 1)) * constantCoeff (A 1 0) at e
    linear_combination e

#print axioms katoRegCross40
set_option maxHeartbeats 1800000 in
theorem katoRegArithmetic40 {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (q : ι → L) (H : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q H))
    (Y : Fin 2 → PowerSeries L) (A : Matrix (Fin 2) (Fin 2) (PowerSeries L)) (r : ℕ)
    (P b α β t : K) (s x y : L) (ρ : Fin 2 → L)
    (hp : P ≠ 0) (hu : P - (b - 1)^2 ≠ 0) (hw : 2 - b ≠ 0)
    (hdet : P + 1 - b ≠ 0) (hβ : β ≠ 0) (ht : t ≠ 0) (hn : s ≠ 0)
    (he : ∀ i, algebraMap K L b * ρ i - algebraMap K L P * ρ i ^ 2 = 1)
    (hne : ρ 0 ≠ ρ 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L b)] *
        (!![algebraMap K L b, algebraMap K L P; -1, 0])⁻¹) *ᵥ ![1, -ρ j])
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c)
    (lead : ∀ j, signedRowCoeff r Y 0 + ρ j * signedRowCoeff r Y 1 =
      s * ((1 - ρ j) ^ 2 * (x + ρ j * y)))
    (Z : Fin 2 → PowerSeries L) {h g : PowerSeries L} (hh : h ≠ 0)
    (fraction : ∀ i, Y i * h = Z i * g)
    (low : ∀ k < r, signedRowCoeff k Y = 0) :
    ∀ i, acRootSeries ρ Z 0 * A i 1 ≠ acRootSeries ρ Z 1 * A i 0 := by
  have sep := katoRegCross40 q H hi Y A r P b α β t s x y ρ hp hu hw hdet hβ ht hn
    he hne hA pair lead
  have ac : signedRowCoeff r Y ≠ 0 := by
    intro e
    exact sep 0 (by simp [e])
  exact katoArithmeticCross39 ρ Y Z A hh fraction r low ac sep

#print axioms katoRegArithmetic40
end Q484.Signed

