import Q484.JointCrystal.Entry75OrdinaryDegree
import Q484.JointCrystal.Entry75Window
import Q484.JointCrystal.Entry75Action
import Q484.JointCrystal.Entry75Field
import Q484.JointCrystal.Entry75BasisActual
import Q484.JointCrystal.Entry75IntegralDisc

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75OrdinaryActual [IsAlgClosed K] {E : Type} [Field E] [CharZero E]
    [FiniteDimensional ℚ E] (dim : Module.finrank ℚ E = 2)
    (π : E) (ns : ∀ q : ℚ, algebraMap ℚ E q ≠ π)
    (action : CurveAction r s e f v A)
    (t : ℤ) (d : ℕ) (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (ρ : E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (act : ρ π = LinearMap.toMatrix s' s' v)
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun z : E × Fin 2 × Fin 2 => ρ z.1 z.2.1 z.2.2))) = 2 ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun z : E × Fin 2 × Fin 2 => ρ z.1 z.2.1 z.2.2))) (originalMarks l g) := by
  obtain ⟨inter, hl, tr, det⟩ := action.spec
  obtain ⟨P, _, basis⟩ := entry75BasisActual F s s' v alg
  rw [← act] at basis
  have hn (n : ℤ) : (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
    have nz : π - (n:E) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ns (n : ℚ)))
    have u := (isUnit_iff_ne_zero.mpr nz).map ρ
    rw [map_sub, map_intCast, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at u
    let C := L⁻¹ * (algebraMap F K).mapMatrix P.val
    have unit : IsUnit C :=
      (by
        apply IsUnit.mul
        · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, hl, Ring.inverse_one]
          exact isUnit_one
        · exact P.isUnit.map (algebraMap F K).mapMatrix)
    have hL : IsUnit (L).det := by rw [hl]; exact isUnit_one
    have chain : C * ρ π = (algebraMap F K).mapMatrix A * C := by
      change (L⁻¹ * _) * _ = A.map (algebraMap F K) * (L⁻¹ * _)
      rw [Matrix.mul_assoc, basis, ← Matrix.mul_assoc]
      have link : L⁻¹ * T = A.map (algebraMap F K) * L⁻¹ := by
        calc
          _ = L⁻¹ * (T * L) * L⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc _ L L⁻¹, Matrix.mul_nonsing_inv L hL, mul_one]
          _ = _ := by rw [inter, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL, one_mul]
      rw [link, Matrix.mul_assoc]
    have shifted : C * (ρ π - (n : Matrix (Fin 2) (Fin 2) K)) =
        (algebraMap F K).mapMatrix (A - (n : Matrix (Fin 2) (Fin 2) F)) * C := by
      rw [map_sub, map_intCast, mul_sub, sub_mul, chain, (Int.cast_commute n C).eq]
    have eq := congrArg Matrix.det shifted
    rw [Matrix.det_mul C _, Matrix.det_mul _ C] at eq
    intro zero
    have hz : ((algebraMap F K).mapMatrix (A - (n : Matrix (Fin 2) (Fin 2) F))).det = 0 := by
      simpa [Matrix.det_fin_two] using congrArg (algebraMap F K) zero
    rw [hz, zero_mul] at eq
    rw [Matrix.isUnit_iff_isUnit_det] at unit
    exact mul_ne_zero unit.ne_zero u eq
  have gen := entry75Window a ha l g A L T hl inter
    (entry75IntegralDisc (K:=K) A t d ht hdeg hn) e₀ U D m hu hd data
  obtain ⟨yt,yd,orbit,marks⟩ := entry75Field P T (ρ π) basis (originalMarks l g) gen
  rw [ordinary_period_field F dim π ns ρ]
  exact ⟨katz_matrix_degree orbit A.trace A.det (yt.trans tr).symm (yd.trans det).symm, marks⟩

#print axioms entry75OrdinaryActual
end Q484.JointCrystal
