import Q484.JointCrystal.ManyNodeBox
import Q484.JointCrystal.CurveBoxMatrix

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Upper
noncomputable section
variable {S I J Γ : Type} [Group Γ] {d N : ℕ}
    (h₁ : Fin d ≃ Letter S) (h₂ : Fin d ≃ Col I J)
    (ρ : Γ →* CoordinateAut (Letter S) N)

def pairChartColEquivN7 (N : ℕ) :
    (Letter S → ZMod N) ≃ₗ[ZMod N] (Col I J → ZMod N) where
  toFun x i := x (h₁ (h₂.symm i))
  invFun x i := x (h₂ (h₁.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairChartColN7 : Γ →* CoordinateAut (Col I J) N where
  toFun g := ((pairChartColEquivN7 h₁ h₂ N).symm.trans (ρ g)).trans
    (pairChartColEquivN7 h₁ h₂ N)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change pairChartColEquivN7 h₁ h₂ N (ρ 1 ((pairChartColEquivN7 h₁ h₂ N).symm x)) = x
    rw [map_one]
    exact (pairChartColEquivN7 h₁ h₂ N).apply_symm_apply x
  map_mul' g f := by
    apply LinearEquiv.ext
    intro x
    let e := pairChartColEquivN7 h₁ h₂ N
    change e (ρ (g*f) (e.symm x)) = e (ρ g (e.symm (e (ρ f (e.symm x)))))
    rw [map_mul, e.symm_apply_apply] <;> rfl

theorem pairChartCol_matrixN7 [Fintype S] [DecidableEq S]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (g : Γ) :
    manyNodeBoxMatrix N h₁ (ρ g) = curveBoxMatrix h₂ (pairChartColN7 h₁ h₂ ρ) g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change LinearMap.toMatrix' (ρ g).toLinearMap (h₁ i) (h₁ j) =
    LinearMap.toMatrix' (pairChartColN7 h₁ h₂ ρ g).toLinearMap (h₂ i) (h₂ j)
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have hs : (pairChartColEquivN7 h₁ h₂ N).symm (Pi.single (h₂ j) 1) =
      Pi.single (h₁ j) 1 := by
    funext a
    change (Pi.single (h₂ j) 1 : Col I J → ZMod N) (h₂ (h₁.symm a)) = _
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  change ρ g (Pi.single (h₁ j) 1) (h₁ i) =
    ρ g ((pairChartColEquivN7 h₁ h₂ N).symm (Pi.single (h₂ j) 1)) (h₁ (h₂.symm (h₂ i)))
  rw [hs, h₂.symm_apply_apply]

#print axioms pairChartCol_matrixN7
end
end Q484.JointCrystal


