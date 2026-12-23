import JMapBridgeN6CompactSmoothingOperator
import JMapBridgeN6CoreTripleNorm

namespace Q484.PackSeven
open Q484.Projection
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/- N6Kodaira 在 n6CompactSmoothingOperator 的 repr、component、cont 处按 k
   使用同一 R。实际核心 E、完备化 H、嵌入 ιH 和稠密性由几何模型提供。
   Q、有限维像、连续延拓 T 及核心作用须由实际平滑族提供；D 和 ιW
   待代入实际微分和二形式嵌入。另需原卡的逼近、对称和交换子界，回接后复验。 -/
theorem n6FiniteSmoothingAlt {I E H : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (denseH : DenseRange ιH)
    (Q : E →ₗ[ℝ] E) [FiniteDimensional ℝ (LinearMap.range Q)]
    (T : H →L[ℝ] H)
    (act : ∀ v : I → E, T (n6CoreForm ιH v) = n6CoreForm ιH (fun i => Q (v i))) :
    ∃ R : H → I → E, (∀ y, T y = n6CoreForm ιH (R y)) ∧
      (∀ v : I → E, ∀ i, R (n6CoreForm ιH v) i = Q (v i)) ∧
      ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (D : I → E →ₗ[ℝ] E) (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W),
        Continuous (fun y => n6CoreAlt D ιW (R y)) := by
  let L : (I → LinearMap.range Q) →ₗ[ℝ] H :=
    { toFun := fun v => n6CoreForm ιH (fun i => (v i).val)
      map_add' := fun x y => ιH.map_add (WithLp.toLp 2 (fun i => (x i).val))
        (WithLp.toLp 2 (fun i => (y i).val))
      map_smul' := fun a x => ιH.map_smul a (WithLp.toLp 2 (fun i => (x i).val)) }
  have inj : Function.Injective L := by
    intro x y h
    change ιH (WithLp.toLp 2 (fun i => (x i).val)) =
      ιH (WithLp.toLp 2 (fun i => (y i).val)) at h
    have eq : (fun i => (x i).val) = (fun i => (y i).val) :=
      WithLp.toLp_injective 2 (ιH.injective h)
    exact funext fun i => Subtype.ext (congrFun eq i)
  have closed : IsClosed (LinearMap.range L : Set H) :=
    (LinearMap.range L).isClosed_of_finiteDimensional
  have mem (y : H) : T y ∈ LinearMap.range L := by
    change y ∈ T ⁻¹' (LinearMap.range L : Set H)
    refine closure_minimal ?_ (closed.preimage T.continuous) (denseH y)
    rintro _ ⟨v,rfl⟩
    let x : I → E := WithLp.ofLp v
    exact ⟨fun i => Q.rangeRestrict (x i), (act x).symm⟩
  let e := LinearEquiv.ofInjective L inj
  let t : H → LinearMap.range L := fun y => ⟨T y,mem y⟩
  let r := fun y => e.symm (t y)
  let R := fun y i => (r y i).val
  have ct : Continuous t := T.continuous.subtype_mk mem
  have cr : Continuous r := e.symm.toLinearMap.continuous_of_finiteDimensional.comp ct
  have repr (y : H) : T y = n6CoreForm ιH (R y) := by
    exact congrArg Subtype.val (e.apply_symm_apply (t y)).symm
  refine ⟨R,repr,?_,?_⟩
  · intro v i
    have h := (repr (n6CoreForm ιH v)).symm.trans (act v)
    unfold n6CoreForm at h
    exact congrFun (WithLp.toLp_injective 2 (ιH.injective h)) i
  intro W _ _ D ιW
  have cd (i j : I) : Continuous (fun y => D i (R y j)) :=
    ((D i).comp (LinearMap.range Q).subtype).continuous_of_finiteDimensional.comp
      ((continuous_apply j).comp cr)
  have ca : Continuous (fun y => fun ij : I × I =>
      D ij.1 (R y ij.2) - D ij.2 (R y ij.1)) :=
    continuous_pi fun ij => (cd ij.1 ij.2).sub (cd ij.2 ij.1)
  exact ιW.continuous.comp (((PiLp.continuous_toLp 2 (fun _ : I × I => E)).comp ca).const_smul
    ((Real.sqrt 2)⁻¹))

#print axioms n6FiniteSmoothingAlt
end Q484.PackSeven
