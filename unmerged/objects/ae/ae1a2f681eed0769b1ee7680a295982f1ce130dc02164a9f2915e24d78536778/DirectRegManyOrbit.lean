import Q484.HeightGrid.PolynomialExclusion
import Q484.MovingCompare.OrbitLetters
import Q484.Compression.OrbitWordRank
import Q484.Compression.ProductBounds
import Q484.Tensor.OrbitSelection
import Q484.General.PolynomialWordEval
import Q484.MovingCompare.OrbitStream

import Q484.HeightGrid.OrbitPolynomial
import Q484.SignedFull.DirectRegManySum
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.JointCrystal Q484.CrystalFull
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
open Q484.MovingCompare Q484.General Q484.Criterion Matrix MvPolynomial
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s H N : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ W : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

theorem manyOrbitModel {S E : Type} [Fintype S] [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h L : ℕ} (a : Option (Letter S) → Fin L)
    (read : sliceWords m s × sliceEndpoint H m N s → sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : (K →ₐ[ℚ] ℂ) → Words S h → E) (v : OrbitLetters τ g x Z digits)
    (node : W → K) (scale : K)
    (out : Words S h → Matrix (sliceEndpoint H m N s) X K) (input : Matrix X (sliceEndpoint H m N s) K)
    (op : Fin (m*s) × Bool → ℕ → Matrix X X (MvPolynomial W K))
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hop : ∀ t j, j ∈ waveIndices x →
      (op t j).map (eval node) = ((digits t (u t j)).map Z).prod)
    (fee rank digits₀ : ℕ)
    (hrank : ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial W K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    {B : ℝ} (hB : 0 ≤ B) (hcost : manyWordCost S h L * B ≤ R)
    (ho : ∀ b i j, ‖(orbitEmbedding τ g scale • (out b).map (orbitEmbedding τ g)) i j‖ ≤ B)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    (∀ b i j, read i j (Y (orbitEmbedding τ g) b) =
      ((scale • (sliceMatrix poly word ((out b).map C) (input.map C)).map (eval node)).map (orbitEmbedding τ g)) i j) →
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (fun i j => read i j (manyWordSum a Y (orbitEmbedding τ g))) := by
  intro poly model
  let total := Matrix.of fun i j => ∑ b, (manyWordWeight a b : K) * out b i j
  have hout (i j) : ‖(orbitEmbedding τ g scale • total.map (orbitEmbedding τ g)) i j‖ ≤ R := by
    have h' := manyOut_bound a (fun b => orbitEmbedding τ g scale • (out b).map (orbitEmbedding τ g)) hB ho i j
    simp only [total,Matrix.smul_apply,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,map_intCast,
      smul_eq_mul,Finset.mul_sum,manyOut,mul_left_comm] at h' ⊢
    exact h'.trans hcost
  have reg := orbit_polynomial_model v node scale total input op w c u hu hop fee rank digits₀
    hrank hc R δ coreBound cap entryBound budget tolerance hU hV hR hd hb he ha hout hi hcore
    hbudget hleft hright hcap hentry hdigits htol
  have eq : (fun i j => read i j (manyWordSum a Y (orbitEmbedding τ g))) =
      ((scale • (sliceMatrix poly word (total.map C) (input.map C)).map (eval node)).map (orbitEmbedding τ g)) := by
    funext i j
    simp only [manyWordSum,map_sum,map_smul,smul_eq_mul,model,Matrix.map_apply,Matrix.smul_apply,
      sliceMatrix,Matrix.of_apply,Matrix.mul_apply,total,map_mul,map_intCast,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact reg

#print axioms manyOrbitModel
end Q484.Signed.Direct
