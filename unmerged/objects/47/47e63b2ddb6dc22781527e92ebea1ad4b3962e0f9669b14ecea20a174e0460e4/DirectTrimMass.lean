import Q484.SignedFull.DirectTrimDegree
import Q484.SignedFull.DirectChartMass
import Q484.MixedFull.ProductJet
import Q484.Local.WholeDegree
import Q484.HeightFull.ChartArgument

namespace Q484.HeightGrid
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.Crystal Q484.Height MvPolynomial
open scoped Classical
variable {F V I I₀ J₀ S W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    {d J D : ℕ}
set_option maxHeartbeats 2000000

theorem direct_repl_degree
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (shift : W → Equiv.Perm I) (except : W → S → Finset I)
    (T : Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (lift : W → S → Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (hp : ∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D) :
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let repl := fun v u => eraseRows (mask v u) (op v u) *
      (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    ∀ v u i j, (repl v u i j).totalDegree ≤ D := by
  intro op mask corr repl v u i j
  refine wholeDegree (eraseRows (mask v u) (op v u)) (corr v) (lift v u) ?_ i j
  intro x y
  rw [eraseRows, Matrix.of_apply]
  split
  · simp
  · exact productJet_degree (poly u) D (hp u) (productPerm d J (shift v) x) (productPerm d J (shift v) y)


theorem direct_trim_mass [Fintype V] (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (shift : W → Equiv.Perm I) (except : W → S → Finset I)
    (T : Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (lift : W → S → Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (hp : ∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ D) :
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let repl := fun v u => eraseRows (mask v u) (op v u) *
      (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C

    ∀ {B : ℝ}, (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ B) →
    ∀ v (σ : F →ₐ[ℚ] ℂ) u i,
    ∑ j, nodeMass σ 1 (((repl v u).map (chartSubstitution row col scale idx)) i j) ≤
      (Fintype.card (JetIndex d J × I):ℝ) * (((D:ℝ)+1)^Fintype.card V * B * (max 1 (3*(scale:ℝ)))^D) := by
  intro op mask corr repl B hB v σ u i
  refine (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => ((D:ℝ)+1)^Fintype.card V * B * (max 1 (3*(scale:ℝ)))^D) ?_).trans ?_
  · intro j _
    rw [Matrix.map_apply]
    exact Q484.Signed.Direct.directChartMass σ row col scale idx (repl v u i j)
      (direct_repl_degree poly shift except T lift hp v u i j) (hB v σ.toRingHom u i j)
  · simp

#print axioms direct_trim_mass
end Q484.HeightGrid
