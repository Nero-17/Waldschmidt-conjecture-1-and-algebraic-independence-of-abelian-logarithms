import Q484.HeightFull.ChosenSignedPointShort
import Q484.SignedFull.DirectPsiRowLog

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightFull Q484.Geometry Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Scales Filter
open scoped Classical PeriodPair CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def psiManyCoord {k F : Type} [Field k] [Field F] [DecidableEq k] [DecidableEq F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F) (T : D.toAffine.Point) : Fin 3 → F :=
  let x := affineCoords E.toAffine (jetLabelPoint e T) false
  let y := affineCoords E.toAffine (jetLabelPoint e T) true
  if T = 0 then 0 else ![b T,x+E.b₂/12,2*y+E.a₁*x+E.a₃]

theorem psiManyCoord_price (r : ℕ) {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ m : ℕ in atTop, 2*(C*((m^(2*r):ℕ):ℝ))^3 ≤ Real.exp ((smoothR m)^2) := by
  filter_upwards [psiRow_log,eventually_gt_atTop 0,
    smooth_top.eventually (eventually_ge_atTop (Real.log 2 + 3*Real.log C)),
    smooth_top.eventually (eventually_ge_atTop (6*(r:ℝ)+1))] with m hx hm hC hr
  have cp : 0 < C := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul cp.ne' (by positivity), Real.log_pow]
  push_cast
  linarith only [hC,mul_le_mul_of_nonneg_right hr (smoothR_pos m).le,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg r)]

variable {I K : Type} [Finite I] [Field K] [NumberField K] {A : I → AbelianVariety K}
    (e₀ : ∀ i, (A i).variety.left ⟶ space (Fin 3) K)
    (g₂ g₃ : I → K) [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]

theorem psiManyCoord_bounds
    (input : ∀ i (σ : K →+* ℂ), letI := σ.toAlgebra
                                letI := vectorArchShortElliptic (g₂ i) (g₃ i) σ
                                VectorArchInput (A:=A i) (e₀ i) (markedShort (g₂ i) (g₃ i)))
    (h4 : ∀ i, IsIntegral ℤ (markedShort (g₂ i) (g₃ i)).a₄)
    (h6 : ∀ i, IsIntegral ℤ (markedShort (g₂ i) (g₃ i)).a₆) (r s : ℕ) :
    ∀ᶠ m : ℕ in atTop, let N := m^(2*r)
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      (k : Type) [Field k] [DecidableEq k] (D : I → WeierstrassCurve k)
      (_ : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2),
      let E := fun i => (markedShort (g₂ i) (g₃ i)).baseChange F
      ∀ e : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (D i).toAffine.Point,
      ∃ b : ∀ i, (D i).toAffine.Point → F,
        let coord := fun i => psiManyCoord (D i) (E i) (e i) (b i)
        (∀ i, JetModelSlopeLaw (D i) (E i) (e i) (b i)) ∧
        (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) ∧
        (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
        0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(s+2) := by
  choose C hc bd using fun i => signed_point_short_bounds (e₀ i) (g₂ i) (g₃ i) (input i) (h4 i) (h6 i)
  filter_upwards [eventually_all.mpr (fun i => psiManyCoord_price r (hc i)),
    eventually_gt_atTop 0, smooth_top.eventually (eventually_ge_atTop 1)] with m price hm hR
  intro N F _ _ _ _ k _ _ D card E e
  have hn : 0 < N := pow_pos hm _
  choose b law bound using fun i => bd i F k (D i) N hn (card i) (e i)
  have both (i : I) (T : (D i).toAffine.Point) (ht : N • T = 0) (j : Fin 3) :
      let v := psiManyCoord (D i) (E i) (e i) (b i) T j
      IsIntegral ℤ (((12*N^4:ℕ):F)*v) ∧ ∀ σ : F →+* ℂ, ‖σ v‖ ≤ Real.exp ((smoothR m)^2) := by
    by_cases hz : T = 0
    · simp [psiManyCoord,hz,isIntegral_zero,(Real.exp_pos _).le]
    have h := bound i T ht hz (j+2)
    have h' := And.intro h.1 (fun σ => (h.2 σ).trans (price i))
    have perm (x y z : F) : ![z,x,y] j = ![x,y,z] (j+2) := by fin_cases j <;> rfl
    simp only [psiManyCoord,if_neg hz,perm]
    exact h'
  exact ⟨b,law,fun i P ht j => (both i P ht j).1,
    fun σ i P ht j => (both i P ht j).2 σ,sq_nonneg _,
    pow_le_pow_right₀ hR (by omega)⟩

#print axioms psiManyCoord_bounds
end
end Q484.Signed.Direct

