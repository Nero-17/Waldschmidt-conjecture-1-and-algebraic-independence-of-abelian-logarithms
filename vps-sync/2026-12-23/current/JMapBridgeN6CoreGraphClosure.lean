import JMapBridgeN6CoreTripleNorm

namespace Q484.Projection
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

def n6GraphFormMap : (I → E) →ₗ[ℝ] H :=
  ιH.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (I → E)).symm.toLinearMap

def n6GraphAltMap : (I → E) →ₗ[ℝ] W :=
  let diff : (I → E) →ₗ[ℝ] (I × I → E) := LinearMap.pi fun ij : I × I =>
    (D ij.1).comp (LinearMap.proj (φ := fun _ : I => E) ij.2) - (D ij.2).comp (LinearMap.proj (φ := fun _ : I => E) ij.1)
  ιW.toLinearMap.comp ((Real.sqrt 2)⁻¹ •
    ((WithLp.linearEquiv 2 ℝ (I × I → E)).symm.toLinearMap.comp diff))

def n6GraphPairMap : E →ₗ[ℝ] WithLp 2 (U × H) :=
  (WithLp.linearEquiv 2 ℝ (U × H)).symm.toLinearMap.comp
    (ιU.toLinearMap.prod ((n6GraphFormMap ιH).comp (LinearMap.pi D)))

def n6GraphS : Submodule ℝ (WithLp 2 (U × H)) :=
  (LinearMap.range (n6GraphPairMap D ιH ιU)).topologicalClosure

def n6GraphK : Submodule ℝ H :=
  ((LinearMap.ker (n6GraphAltMap D ιW)).map (n6GraphFormMap ιH)).topologicalClosure

theorem n6GraphRange (comm : ∀ i j u, D i (D j u) = D j (D i u)) :
    ∀ p ∈ n6GraphS D ιH ιU, p.snd ∈ n6GraphK D ιH ιW := by
  have hK : IsClosed (n6GraphK D ιH ιW : Set H) := Submodule.isClosed_topologicalClosure _
  have cs : Continuous (fun p : WithLp 2 (U × H) => p.snd) := by fun_prop
  have sub : (LinearMap.range (n6GraphPairMap D ιH ιU) : Set (WithLp 2 (U × H))) ⊆
      (fun p : WithLp 2 (U × H) => p.snd) ⁻¹' (n6GraphK D ιH ιW : Set H) := by
    rintro _ ⟨u,rfl⟩
    refine Submodule.le_topologicalClosure
      ((LinearMap.ker (n6GraphAltMap D ιW)).map (n6GraphFormMap ιH))
      (show n6CoreForm ιH (fun i => D i u) ∈
        (LinearMap.ker (n6GraphAltMap D ιW)).map (n6GraphFormMap ιH) from ?_)
    refine ⟨fun i => D i u, ?_, rfl⟩
    change n6CoreAlt D ιW (fun i => D i u) = 0
    have ez : (fun ij : I × I => D ij.1 (D ij.2 u) - D ij.2 (D ij.1 u)) = 0 :=
      funext fun ij => sub_eq_zero.mpr (comm ij.1 ij.2 u)
    unfold n6CoreAlt
    rw [ez]
    simp
  exact fun _ hp => closure_minimal sub (hK.preimage cs) hp

theorem n6GraphAdjoint (y : H) (z : U) :
    (∀ u : E, ⟪y, n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z, ιU u⟫_ℝ) ↔
    (∀ p ∈ n6GraphS D ιH ιU, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) := by
  constructor
  · intro test
    have cc : IsClosed {p : WithLp 2 (U × H) | ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have sub : (LinearMap.range (n6GraphPairMap D ιH ιU) : Set (WithLp 2 (U × H))) ⊆
        {p | ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ} := by
      rintro _ ⟨u,rfl⟩
      exact test u
    exact fun _ hp => closure_minimal sub cc hp
  · intro test u
    exact test (n6GraphPairMap D ιH ιU u)
      (Submodule.le_topologicalClosure (LinearMap.range (n6GraphPairMap D ιH ιU))
        (LinearMap.mem_range_self _ u))

/- N6Kodaira (842–881) 在闭图求解处调用 n6CoreGraphClosure。
实际光滑核 E、三个等距嵌入、D/A 的交换、伴随、曲率下界及同一三元组的
联合稠密性 dense 尚须由原链给出。将 T f 送入 N6Mean 前还须几何正则性。 -/
theorem n6CoreGraphClosure [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (dense : ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v))) :
    let S := n6GraphS D ιH ιU
    let K := n6GraphK D ιH ιW
    (∀ p ∈ S, p.snd ∈ K) ∧
    (∀ (y : H) (z : U),
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) ↔
      (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ)) ∧
    (∀ v : I → E, c * (M : ℝ) * ‖n6CoreForm ιH v‖ ^ 2 ≤
      ‖n6CoreAdj A ιU v‖ ^ 2 + ‖n6CoreAlt D ιW v‖ ^ 2) ∧
    (∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      (∀ f : H, Real.sqrt (c * (M : ℝ)) * ‖T f‖ ≤ ‖f‖) ∧
      ∀ f ∈ K, WithLp.toLp 2 (T f,f) ∈ S ∧
        (∀ v : U, WithLp.toLp 2 (v,(0 : H)) ∈ S → ⟪T f,v⟫_ℝ = 0) ∧
        ∀ u : U, WithLp.toLp 2 (u,f) ∈ S →
          ‖T f‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 = ‖T f‖ ^ 2 + ‖u - T f‖ ^ 2 ∧
          (‖u‖ = ‖T f‖ ↔ u = T f) := by
  intro S K
  have hS : IsClosed (S : Set (WithLp 2 (U × H))) := Submodule.isClosed_topologicalClosure _
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have rk := n6GraphRange D ιH ιU ιW comm
  have eqv := n6GraphAdjoint D ιH ιU
  exact ⟨rk,eqv,n6CoreTripleSolution D A ιH ιU ιW S hS K hK rk c M hc hM adj curvature
    (fun y hy z test => dense y hy z ((eqv y z).mpr test))⟩

#print axioms n6CoreGraphClosure
end
end Q484.Projection
