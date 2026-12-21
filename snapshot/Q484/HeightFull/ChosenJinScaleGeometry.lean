import Q484.HeightFull.ChosenJinSample
import Q484.AddChange.Multiply
import Q484.AddChange.Weighted
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxHeartbeats 2200000
noncomputable section

def chosenJinScaleGeometry {F I V U : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I]
    {c : ℕ} {R A B H : ℝ} {x : I → V → F} (geo : ChainShiftJetGeometry c R A B H x)
    (p : ℕ) (hp : 0 < p) (y : I → U → F)
    (eq : ∀ i w, y i w = 0 ∨ ∃ j, y i w = (p:F)^3 * x i j) :
    ChainShiftJetGeometry c R (A + 3 * Real.log p) B (H + 3 * Real.log p) y := by
  have hn (v : FinitePlace F) : v (p:F) ≤ 1 :=
    (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one (by simp) (map_one v)
  have ha (v : InfinitePlace F) : ‖v.embedding (p:F)‖ = Real.exp (Real.log p) := by
    rw [map_natCast,Complex.norm_natCast,Real.exp_log (by positivity)]
  have one : jointEnvelope (fun z : F => z = (p:F)) (Real.log p) := by
    refine ⟨fun _ => 0,fun _ => Real.log p,fun _ => le_rfl,fun _ =>
      Real.log_nonneg (by exact_mod_cast hp),?_,?_,?_⟩
    · rintro v z rfl
      simpa using hn v
    · rintro v z rfl
      exact (ha v).le
    · intro s
      unfold coefficientCost
      rw [← Finset.sum_mul,infinite_weight_normalized,one_mul]
      simp
  refine {geo with row := ?_,archBound := ?_,finBound := ?_}
  · intro i
    have e := jointEnvelope_multiply (geo.row i) one 3
    apply e.mono _ (by simp)
    rintro _ ⟨w,rfl⟩
    rcases eq i w with hz|⟨j,hj⟩
    · exact Or.inl hz
    exact Or.inr ⟨x i j,p,3,⟨j,rfl⟩,rfl,le_rfl,(mul_comm _ _).trans hj.symm⟩
  · intro v i h w
    rcases eq i w with hz|⟨j,hj⟩
    · rw [hz,map_zero,norm_zero]; exact (Real.exp_pos _).le
    rw [hj,map_mul,map_pow,norm_mul,norm_pow,ha,Real.exp_add,mul_comm]
    refine mul_le_mul (geo.archBound v i h j) ?_ (by positivity) (by positivity)
    rw [← Real.exp_nat_mul]; simp
  · intro incidence f hf inj
    obtain ⟨b,hb,cost,reg⟩ := geo.finBound f hf inj
    refine ⟨b,hb,cost,?_⟩
    intro v i hi w
    rcases eq i w with hz|⟨j,hj⟩
    · rw [hz,map_zero]; exact (Real.exp_pos _).le
    rw [hj,map_mul,map_pow]
    exact (mul_le_of_le_one_left (NonnegHomClass.apply_nonneg v _)
      (pow_le_one₀ (NonnegHomClass.apply_nonneg v _) (hn v))).trans (reg v i hi j)
#print axioms chosenJinScaleGeometry
end
end Q484.MovingCompare
