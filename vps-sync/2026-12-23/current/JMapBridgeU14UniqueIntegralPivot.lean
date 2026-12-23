import Q484.HeightFull.Projection
import Q484.HeightFull.LatticeBasis
import Q484.Height.Kernel

namespace Q484.Height
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {I T Y : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]

/- U14lift 条件支援，原文 2388–2395。I 是去掉末坐标后的指标，非空对应 r ≥ 2。
   φ、T、Y 和 ht 待由实际局部化映射、扭点项、局部目标及扭点单射替换。
   log、a、hk 待由局部对数和核的统一消去指数替换。
   q、hq、hn 须取同一自由生成系的对数、坐标公式及末项非零证明。
   U14lift 的整数换基处取下面的 J 与唯一提升 e，U14 的 Gram 合同处
   对每列代入最后的函数等式，包含 none 坐标。原件到位后须实代并复验。 -/
theorem u14UniqueIntegralPivot
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (q : Option I → ℚ_[p]) (a : ℕ)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (hk : ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0)
    (hq : ∀ x t, log (φ (x,t)) = ∑ i, q i * algebraMap ℤ_[p] ℚ_[p] (x i))
    (hn : q none ≠ 0) :
    let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] := ∑ i, q i • LinearMap.proj i
    let lift := fun z : LinearMap.ker φ => fun i => algebraMap ℤ_[p] ℚ_[p] (z.val.1 i)
    ∃ hf : f (Pi.single none 1) ≠ 0, ∃ J : Matrix I I ℤ, J.det ≠ 0 ∧
      (∃! e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        ∀ i j, kernelTail φ (e j) i = (J i j : ℤ_[p])) ∧
      ∀ e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        (∀ i j, kernelTail φ (e j) i = (J i j : ℤ_[p])) →
        ∀ j, f (lift (e j)) = 0 ∧
          lift (e j) = ∑ i, (J i j : ℚ_[p]) • (logKernelBasis f hf i).val := by
  intro f lift
  have hf : f (Pi.single none 1) ≠ 0 := by
    simpa [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.single_apply, mul_ite] using hn
  obtain ⟨inj,b,hb⟩ := kernelTail_full φ log q a ht hk hq hn
  obtain ⟨basis,J,tail,hJ⟩ := integral_lattice_basis (kernelTail φ) inj b hb
  refine ⟨hf,J,hJ,⟨basis,tail,?_⟩,?_⟩
  · intro e he
    apply DFunLike.ext
    intro j
    apply inj
    exact funext fun i => (he i j).trans (tail i j).symm
  intro e he j
  have hz : f (lift (e j)) = 0 := by
    have eq := hq (e j).val.1 (e j).val.2
    have zero : φ ((e j).val.1, (e j).val.2) = 0 := (e j).property
    rw [zero, map_zero] at eq
    simpa only [f, lift, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] using eq.symm
  refine ⟨hz,?_⟩
  let x : LinearMap.ker f := ⟨lift (e j),hz⟩
  have hx : x = ∑ i, (J i j : ℚ_[p]) • logKernelBasis f hf i := by
    apply kernel_tail_injective f hf
    funext k
    change algebraMap ℤ_[p] ℚ_[p] (kernelTail φ (e j) k) =
      ((∑ i, (J i j : ℚ_[p]) • logKernelBasis f hf i : LinearMap.ker f).val) (some k)
    rw [he, map_intCast]
    simp [logKernelBasis_apply, Finset.sum_apply, Pi.single_apply]
  exact (congrArg Subtype.val hx).trans (by simp [Submodule.coe_sum])

#print axioms u14UniqueIntegralPivot
end Q484.Height
