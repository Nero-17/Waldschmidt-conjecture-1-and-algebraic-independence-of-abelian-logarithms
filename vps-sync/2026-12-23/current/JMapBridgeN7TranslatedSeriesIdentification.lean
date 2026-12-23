import Q484.AddGauss.LocalField
import Q484.Local.DiscUnique

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Q484.AddSection Q484.AddBounds Q484.AddChange


/- N7Tate → N7Gauss 条件支援。回接 N7Tate 的译点评价展开时，
   p、L、M、cor、dense 由实际接收域、有限定义域及 Corpet 输入提供。
   A、E、c、hc 和 e、he、he0、ha、hd、han 由同一扩张的参数和局部指数提供。
   f、hf、i、V、hV、haff、X、gen 须取原嵌入、开集和实际生成族。
   对每个 T、N、j，若 a 来自 N7Derivative 的有序除阶乘导数，须另代入
   实际局部半径 s、正性 hs 和译点评价的 HasSum 证明 haLocal。
   逐项识别后将 a 的全盘可和性、求值及统一系数界传给 N7Gauss，原件到后复验。 -/
theorem n7TranslatedSeriesIdentification (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ V)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 0 < N →
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) ∧
        (∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
          Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
          HasSum (fun m => b m * ∏ k, z k ^ m k)
            (ambientEval V (T + e z).toMul (hm z hz) (X j))) ∧
        ∀ (s : ℝ), 0 < s → ∀ a : (Fin n → ℕ) → L,
          (∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ min r s,
            HasSum (fun m => a m * ∏ k, z k ^ m k)
              (ambientEval V (T + e z).toMul (hm z (hz.trans (min_le_left _ _))) (X j))) →
          a = b ∧ (∀ m, ‖a m‖ * r ^ (∑ k, m k) ≤ B) ∧
          ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
            Summable (fun m => ‖a m * ∏ k, z k ^ m k‖) ∧
            HasSum (fun m => a m * ∏ k, z k ^ m k)
              (ambientEval V (T + e z).toMul (hm z hz) (X j)) := by
  obtain ⟨B,r,hB,hr,gauss⟩ :=
    local_gauss p L M E c hc e he he0 ha hd han f hf i V hV haff X gen cor dense
  refine ⟨B,r,hB,hr,?_⟩
  intro T N hN hp ht hi
  obtain ⟨hm,series⟩ := gauss T N hN hp ht hi
  refine ⟨hm,fun j => ?_⟩
  obtain ⟨b,bound,ev⟩ := series j
  have full (z : Fin n → L) (hz : ‖z‖ ≤ r) :
      Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
      HasSum (fun m => b m * ∏ k, z k ^ m k)
        (ambientEval V (T + e z).toMul (hm z hz) (X j)) := by
    obtain ⟨absSum,eq⟩ := ev z hz
    rw [eq]
    exact ⟨absSum,absSum.of_norm.hasSum⟩
  refine ⟨b,bound,full,?_⟩
  intro s hs a haLocal
  let F := fun z : Fin n → L => ∑' m, b m * ∏ k, z k ^ m k
  have same : a = b := by
    funext m
    refine discSeriesUnique a b F (lt_min hr hs) ?_ ?_ m
    · intro z hz
      have h := haLocal z hz
      rw [(ev z (hz.trans (min_le_left _ _))).2] at h
      exact h
    · intro z hz
      exact (ev z (hz.trans (min_le_left _ _))).1.of_norm.hasSum
  subst a
  exact ⟨rfl,bound,full⟩

#print axioms n7TranslatedSeriesIdentification
end
end Q484.AddGauss
