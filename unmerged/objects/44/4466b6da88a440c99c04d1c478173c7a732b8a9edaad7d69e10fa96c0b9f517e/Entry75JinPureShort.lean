import Q484.JointCrystal.Entry75JinPureAbscissa
import Q484.HeightFull.ChosenJinLabel
import Q484.HeightDisk.YSeries
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Tensor Q484.HeightDisk MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
variable {F K V I A : Type} [Field F] [CharZero F] [DecidableEq F] [NontriviallyNormedField K]
    [DecidableEq K] [CharZero K] [IsUltrametricDist K] [LinearOrder I] [AddCommGroup A]
    {N : ℕ} [NeZero N]

theorem entry75JinPureShort (D : WeierstrassCurve.Affine F) (M : WeierstrassCurve F)
    [M.IsElliptic] [D.IsElliptic]
    (a1 : D.a₁ = 0) (a2 : D.a₂ = 0) (a3 : D.a₃ = 0)
    (a4 : D.a₄ = -M.c₄/48) (a6 : D.a₆ = -M.c₆/864)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    (h₁ : ‖σ M.a₁‖ ≤ 1) (h₂ : ‖σ M.a₂‖ ≤ 1) (h₃ : ‖σ M.a₃‖ ≤ 1)
    (h₄ : ‖σ M.a₄‖ ≤ 1) (h₆ : ‖σ M.a₆‖ ≤ 1) (cop : ¬ p ∣ N)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (f : A →+ D.Point)
    (y w : Col I (PairIndex I) → ZMod N)
    (hpure : (columnSplit I N w).2 = (columnSplit I N y).2)
    (side : Bool) (j : Fin 2) (x : V → K) {δ : ℝ} (hd : 0 ≤ δ) :
    let a := fun u => (p:F)^3 * markedX (f (orbitPurePoint β u side j))
    localPair 1 δ (σ (a y)) (eval x (MvPolynomial.map σ (C (a w)))) := by
  intro a
  have he : a w = a y := by simp only [a,orbitPurePoint,hpure]
  rw [he,map_C,eval_C]
  have hn : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
  have hu : ‖σ (a y)‖ ≤ 1 := by
    unfold a
    by_cases hz : f (orbitPurePoint β y side j) = 0
    · rw [hz,show markedX (0:D.Point) = 0 by rfl,mul_zero,map_zero,norm_zero]
      exact zero_le_one
    have hx := (entry75JinPureAbscissa M σ h₁ h₂ h₃ h₄ h₆ hn β
      ((gridModelEquiv M.toAffine D a1 a2 a3 a4 a6).symm.toAddMonoidHom.comp f)
      y w hpure side j x hd).1
    have four : ‖(4:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
    have hb : ‖σ M.b₂‖ ≤ 1 := by
      rw [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h₁
      · rw [norm_mul]; exact mul_le_one₀ four (norm_nonneg _) h₂
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    have hnorm : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
    rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,hnorm,inv_pow,
      inv_mul_le_iff₀ (by positivity : 0 < (p:ℝ)^3),mul_one,
      (chosenJinXY M D a1 a2 a3 a4 a6 _ hz).1,map_add,map_div₀,map_ofNat]
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hx.trans (one_le_pow₀ hp1)) (norm_b₂_div_twelve p _ hb))).trans
      (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))
  exact ⟨hu,hu,by simpa using hd⟩
#print axioms entry75JinPureShort
end Q484.HeightGrid
