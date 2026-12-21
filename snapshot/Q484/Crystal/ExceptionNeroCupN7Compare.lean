import Q484.Crystal.ExceptionNeroCupN7

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
variable {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]

theorem cupN7_columns {V : Type} [AddCommGroup V] [Module K V]
    (g : (K × K) ≃ₗ[K] H) (x : H ≃ₗ[K] V) (cup : V →ₗ[K] V →ₗ[K] K)
    (alt : ∀ a, cup a a = 0)
    (read : cup (x (g (1,0))) (x (g (0,1))) = 1) (a z : H) :
    cup (x a) (x z) = cupN7Pair g.symm a z := by
  obtain ⟨u,rfl⟩ := g.surjective a
  obtain ⟨v,rfl⟩ := g.surjective z
  change _ = (g.symm (g u)).1 * (g.symm (g v)).2 -
    (g.symm (g u)).2 * (g.symm (g v)).1
  rw [g.symm_apply_apply,g.symm_apply_apply]
  have rev : cup (x (g (0,1))) (x (g (1,0))) = -1 := by
    have h := alt (x (g (1,0)) + x (g (0,1)))
    simp only [map_add,LinearMap.add_apply,alt,read,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have decomp (w : K × K) :
      g w = w.1 • g (1,0) + w.2 • g (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    exact congrArg g (by ext <;> simp)
  rw [decomp u,decomp v]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    alt,read,rev,smul_eq_mul]
  ring

set_option maxHeartbeats 5000000
theorem cupN7_compare {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W)
      (pdAffineIntersection W)).homology)
    (x : ∀ i, H ≃ₗ[K] V i) (cup : ∀ i, V i →ₗ[K] V i →ₗ[K] K)
    (alt : ∀ i a, cup i a a = 0)
    (F : ι → pdAffineIntersection W →ₗ[K] K)
    (bd : ∀ i b c, F i (algebraMap W.CoordinateRing (pdAffineIntersection W) b -
      algebraMap (pdInfinityRing W) (pdAffineIntersection W) c) = 0)
    (δ : Derivation K (pdAffineIntersection W) (pdAffineIntersection W))
    (ord : (traceTransportBasis W).transportResidue
      (pdInfZ W (pdAffineIntersection W) * δ (pdLocY W (pdAffineIntersection W))) = -3)
    (y : ∀ i, F i (pdInfZ W (pdAffineIntersection W) *
      δ (pdLocY W (pdAffineIntersection W))) = -3) :
    let g := (traceTransportBasis W).equiv.trans cm.symm
    (∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = F i (traceTransportBasis W).η.val.2) →
    (∀ i a z, cup i (x i a) (x i z) = cupN7Pair g.symm a z) ∧
      cupN7Pair g.symm (g (1,0)) (g (0,1)) = 1 := by
  intro g rows
  refine ⟨?_,cupN7_normalize g⟩
  intro i
  apply cupN7_columns g (x i) (cup i) (alt i)
  rw [rows]
  apply mul_left_cancel₀ (show (-3 : K) ≠ 0 by norm_num)
  exact (traceTransportBasis W).transport_trace_degree (F i) (bd i) _ ord 1
    ((y i).trans (mul_one _).symm)

end Q484.Crystal.NeroFirstCopy
