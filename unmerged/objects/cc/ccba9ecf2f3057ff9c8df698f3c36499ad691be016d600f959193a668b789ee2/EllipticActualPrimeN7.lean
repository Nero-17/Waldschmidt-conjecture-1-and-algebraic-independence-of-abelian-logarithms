import Q484.Unnumbered.EllipticKernelPrimeN7
import Q484.Unnumbered.EllipticAdaptedPrimeN7
import Q484.Unnumbered.EllipticDensePrimeN7
import Q484.Geometry.Adapted
import Q484.Geometry.LocalNorm
import Q484.Rank.KernelLog

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed MvPolynomial Matrix AlgebraicGeometry TopologicalSpace Filter Topology
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [CharZero K]

theorem elliptic_actual_prime_example (main : allPlacesMixedLogarithm)
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    (degree : Q484.Rank.BostDimension A)
    (dim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (topdim : topologicalKrullDim A.variety.left ≤ 1) :
    ∃ (chart : E.parameters (Fin 2)) (l : E.points →+ (Fin 2 → L)),
      E.goodParameters chart ∧ E.normalizedLog p chart l ∧
      ∀ R : E.points, (∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0) →
      ∀ Y : E.points, E.project (fieldSource K) Y = 0 →
      ∃ c : K, l Y = ![0,algebraMap K L c] ∧
      ∀ (f : Kˣ →* Multiplicative L), NormalizedLog p (algebraMap K L) f →
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
      let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
      RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y) 0,l (2 • R + Y) 1,(f a).toAdd] :
        MvPolynomial (Fin 5) K →ₐ[K] L) =
        Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  obtain ⟨D,chart,h,hD,hc,pull⟩ := elliptic_universal_parameters E hu degree dim
  obtain ⟨l,hl,_⟩ := (main K p L dense A E hu).2 2 chart hc
  refine ⟨chart,l,hc,hl,?_⟩
  intro R hnt Y hy
  obtain ⟨b,hb⟩ := Q484.Rank.kernel_log E chart hc p hp.out.pos
    (local_norm p L).2.2.1 l hl Y hy
  have hz (x : E.points) (hx : E.project (fieldSource K) x = 0) :
      E.parameterValues (L := L) chart x 0 = 0 := by
    unfold VectorExtension.parameterValues
    by_cases hm : pointSupport E.total x.toMul ∈ chart.U
    · rw [dite_eq_left hm]
      have hd : pointSupport A.variety (E.project (fieldSource K) x).toMul ∈ D.U := h hm
      have he : chart.evalK x.toMul hm 0 =
          D.evalK (E.project (fieldSource K) x).toMul hd 0 := by
        unfold RegularChart.evalK
        rw [pull]
        exact sectionValue_pullLE E.projection.left D.U chart.U h (D.coord 0) x.toMul.left hm
      rw [he]
      have he0 : ∀ (z : A.points) (hz : z = 0)
          (hm' : pointSupport A.variety z.toMul ∈ D.U), D.evalK z.toMul hm' 0 = 0 := by
        intro z hz hm'
        subst z
        exact hD.1 0
      rw [he0 _ hx hd, map_zero]
    · rw [dite_eq_right hm]
      rfl
  have hy0 : l Y 0 = 0 := by
    obtain ⟨n,hn,ht⟩ := hl Y
    have ht' := (tendsto_pi_nhds.mp (ht 1 Nat.one_pos)) 0
    have hv : (n : L) * l Y 0 = 0 := by
      simp only [one_mul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at ht'
      apply tendsto_nhds_unique ht'
      apply tendsto_const_nhds.congr'
      filter_upwards with k
      rw [hz _ (by rw [map_nsmul, map_nsmul, hy, smul_zero, smul_zero]), mul_zero]
    exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨b 1,?_,?_⟩
  · funext i
    fin_cases i
    · exact hy0
    · exact congrFun hb 1
  intro f hf ℓ hℓ hne
  obtain ⟨c,hc',eq⟩ := elliptic_kernel_prime_example main dense hu hc hl topdim hnt hf
    ℓ hℓ hne D hD h pull Y hy
  have e : c = b 1 := (algebraMap K L).injective
    ((congrFun hc' 1).symm.trans (congrFun hb 1))
  subst c
  exact eq

#print axioms elliptic_actual_prime_example
end Q484.Unnumbered
