import JKTowerTail

namespace Q484.CompareFull.Split
open scoped Classical

theorem towerApproximateLiftMaskedTail {B G F K : Type} [Fintype B] [Fintype G]
    [DecidableEq (B × G)] [Field F] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (A R corr lift : Matrix (B × G) (B × G) F)
    (D : Matrix (B × G) (B × G) K) (except : Finset G) (P : ℝ)
    (tail : ∀ (i j : B × G), i.2 ∉ except → ‖A.map σ i j - D i j‖ ≤ (2 : ℝ)^(-40*P)) :
    let Dstar := Matrix.of fun (i j : B × G) =>
      if i.2 ∈ except then D i j else A.map σ i j
    let E := (A * R).map σ - Dstar + D * (1 - corr.map σ)
    (∀ i j, ‖E i j - σ (lift i j)‖ ≤ (2 : ℝ)^(-40*P)) →
    ∀ i j, ‖((A * R).map σ - (D * corr.map σ + lift.map σ)) i j‖ ≤ (2 : ℝ)^(-40*P) := by
  intro Dstar E err
  refine towerApproximateLiftTail σ lift ((A * R).map σ) D (corr.map σ) Dstar E rfl P ?_ err
  intro i j
  by_cases hi : i.2 ∈ except
  · simp only [Dstar, Matrix.of_apply, if_pos hi, sub_self, norm_zero]
    positivity
  · simpa only [Dstar, Matrix.of_apply, if_neg hi] using tail i j hi

end Q484.CompareFull.Split
