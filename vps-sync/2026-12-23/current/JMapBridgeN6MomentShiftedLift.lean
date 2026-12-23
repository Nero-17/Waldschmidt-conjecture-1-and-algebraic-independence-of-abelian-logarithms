import JMapBridgeN6CoreLaplacianSymmetry
import JMapBridgeN6OrbitPolynomialGrowth
import JMapBridgeN6OrbitMomentBound
import JMapBridgeN6CyclicShiftedDensity

namespace Q484.PackSeven
open scoped InnerProductSpace
open Q484.Projection
set_option maxHeartbeats 2000000

variable {I E U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (ιU : E →ₗᵢ[ℝ] U) (G : Set E)
    (gen : Dense (Submodule.span ℝ (ιU '' G) : Set U))
    (growth : ∀ v ∈ G, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ n : ℕ, ‖((∑ i, (A i).comp (D i) : E →ₗ[ℝ] E) ^ n) v‖ ≤ C * R ^ n)

include adj gen growth

theorem n6MomentShiftedZero (x : U)
    (hx : ∀ v : E, ⟪x, ιU v + ιU (∑ i, A i (D i v))⟫_ℝ = 0) : x = 0 := by
  let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
  obtain ⟨point, _, symm, pos⟩ := n6CoreLaplacianSymmetry D A adj
  have each (v : E) (hv : v ∈ G) : ⟪x,ιU v⟫_ℝ = 0 := by
    obtain ⟨C,R,hC,hR,hg⟩ := growth v hv
    let V := Submodule.span ℝ (Set.range fun n : ℕ => (P ^ n) v)
    obtain ⟨stable, poly⟩ := n6OrbitPolynomialGrowth P v R hR ⟨C,hC,hg⟩
    have bound (u : E) (hu : u ∈ V) : ‖P u‖ ≤ R * ‖u‖ := by
      obtain ⟨B,hB,hb⟩ := poly u hu
      exact n6OrbitMomentBound P symm u R B hR hB hb
    have orth (u : E) (_hu : u ∈ V) : ⟪x,ιU (u + P u)⟫_ℝ = 0 := by
      have he : P u = ∑ i, A i (D i u) := point u
      rw [map_add, he]
      exact hx u
    have mem : v ∈ V := by
      apply Submodule.subset_span
      refine ⟨0,?_⟩
      change (P ^ (0 : ℕ)) v = v
      rw [pow_zero] <;> rfl
    exact n6CyclicShiftedDensity ιU P V R hR (fun u _ => pos u) stable bound x orth v mem
  have spanOrth : (Submodule.span ℝ (ιU '' G) : Set U) ⊆ {y : U | ⟪x,y⟫_ℝ = 0} := by
    intro y hy
    change y ∈ Submodule.span ℝ (ιU '' G) at hy
    change ⟪x,y⟫_ℝ = 0
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,hv,rfl⟩ := hz
      exact each v hv
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul a b _ hb => rw [inner_smul_right, hb, mul_zero]
  have closed : IsClosed {y : U | ⟪x,y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have self : ⟪x,x⟫_ℝ = 0 := closure_minimal spanOrth closed (gen x)
  exact inner_self_eq_zero.mp self

/- N6Kodaira 854–859：在 n6WeakHarmonicJet 的 shifted 位使用此结论。
实际光滑核心须给 D、A、adj、ιU、denseU，构造稠密生成族 G 并逐向量
验证 gen 与 growth。first 和 sections 仍由实际弱正则及闭截面识别消去。
生成族的像已稠密张成，故零性本身不另用 denseU。 -/
theorem n6MomentShiftedLift (_denseU : DenseRange ιU) :
    ∀ x : U, (∀ v : E, ⟪x, ιU v + ιU (∑ i, A i (D i v))⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x,ιU v⟫_ℝ = ⟪ιU u,ιU v⟫_ℝ := by
  intro x hx
  have hz := n6MomentShiftedZero D A adj ιU G gen growth x hx
  exact ⟨0,fun v => by rw [hz, map_zero]⟩

#print axioms n6MomentShiftedZero
#print axioms n6MomentShiftedLift
end Q484.PackSeven
