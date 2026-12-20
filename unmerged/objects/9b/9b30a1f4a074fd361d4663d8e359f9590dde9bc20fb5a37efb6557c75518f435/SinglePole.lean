import Q484.FourierCut.FiniteCover
import Q484.FourierCut.Normalized
import Q484.FourierCut.RatioOpen
import Q484.FourierCut.AffineAnalytic

open CategoryTheory AlgebraicGeometry
namespace Q484.FourierCut
open Metric Q484.Main Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem norm_le_ratio {F : Type} [Field F] {m : ℕ}
    (y : Spec (.of ℂ) ⟶ space (Fin m) F)
    (j i : Fin m) (hj : inChart y j) :
    projectiveNorm y i ≤ ‖affineCoord y j hj i‖ := by
  obtain ⟨x,hx⟩ := normalized_exists y
  apply (projectiveNorm_le_normalized hx i).trans
  rw [hx.chart j hj i, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hx.bound j)

theorem norm_le_local {F : Type} [Field F] [Algebra F ℂ] {m d : ℕ}
    (T : Over (Spec (.of F))) (f : T.left ⟶ space (Fin m) F) (j : Fin m)
    (hm : ⊤ ≤ f ⁻¹ᵁ U F j) (i : Fin m)
    (p : (Fin d → ℂ) → (Over.mk (fieldSpecMap F ℂ) ⟶ T)) (y : Fin d → ℂ) :
    projectiveNorm ((p y).left ≫ f) i ≤
      ‖affineExpEval T p y (f.appLE (U F j) ⊤ hm (sectionEquiv F j (ratio F j i)))‖ := by
  have hv := ratio_value f j hm i (p y).left
  refine (norm_le_ratio ((p y).left ≫ f) j i (hm (show (p y).left (⊥ : PrimeSpectrum ℂ) ∈
    (⊤ : T.left.Opens) from trivial))).trans_eq ?_
  rw [← hv]
  unfold sectionValue
  have he : (p y).left.appLE ⊤ ⊤ (show ⊤ ≤ (p y).left ⁻¹ᵁ ⊤ from le_rfl) =
      (p y).left.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  rw [he]
  rfl

theorem single_pole_balls {d p : ℕ} (hd : 0 < d) {σ : Type*}
    {K : Fin p → Set (Fin d → ℂ)} {h : Fin p → (Fin d → ℂ) → ℂ}
    {ε η ρ W : ℝ} (hε : 0 < ε) {z : (Fin d → ℂ) → σ → ℂ}
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ i (x : Fin d → ℝ), (fun j => (x j : ℂ)) ∈ K i →
      f x ≤ ‖h i (fun j => (x j : ℂ))‖)
    (hz : generatorBalls z (siteDomain ε (localPole K h η)) η ρ W) :
    generatorBalls z (siteDomain ε (fun _ : Fin 1 => {x | f x < η})) η ρ W := by
  intro x hx
  apply hz x
  have hn : (siteDomain ε (localPole K h η))ᶜ.Nonempty := by
    refine ⟨0, ?_⟩
    intro h0
    exact hε.not_ge (h0.1 ⟨0, hd⟩).1
  apply hx.trans_le
  apply (le_infDist hn).mpr
  intro y hy
  apply infDist_le_dist_of_mem
  intro hm
  apply hy
  refine ⟨hm.1, ?_⟩
  intro i hi
  exact hm.2 0 ((hf i y hi.1).trans_lt hi.2)

end Q484.FourierCut

