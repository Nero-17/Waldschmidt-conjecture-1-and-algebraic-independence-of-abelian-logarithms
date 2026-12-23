import JMapSevenN7FixedExponentialCross
import Q484.AddBounds.Stability

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L]


private theorem n7StableNorm [IsUltrametricDist L]
    {X Z : Spec (.of L) ⟶ space I K} {x z : I → L}
    (hx : Normalized X x) (hz : Normalized Z z) {eta : ℝ}
    (cross : ∀ a b, ‖x a * z b - x b * z a‖ ≤ eta) (i : I) (hi : eta < ‖x i‖) :
    ‖z i‖ = ‖x i‖ := by
  have lo : ‖x i‖ ≤ ‖z i‖ :=
    Q484.AddBounds.normalized_stability hx hz i le_rfl (fun j => (cross i j).trans_lt hi)
  refine le_antisymm (Q484.AddBounds.normalized_stability hz hx i le_rfl ?_) lo
  intro j
  rw [mul_comm (z i), mul_comm (z j)]
  exact (cross j i).trans_lt (hi.trans_le lo)

private theorem n7StableAffine [IsUltrametricDist L]
    {X Z : Spec (.of L) ⟶ space I K} {x z : I → L}
    (hx : Normalized X x) (hz : Normalized Z z) {eta c : ℝ}
    (hc : 0 < c) (heta : 0 ≤ eta) (gap : eta < c)
    (cross : ∀ a b, ‖x a * z b - x b * z a‖ ≤ eta) (i : I) (hi : c ≤ ‖x i‖) :
    ‖z i‖ = ‖x i‖ ∧ ∃ hX : inChart X i, ∃ hZ : inChart Z i, ∀ k,
      ‖affineCoord Z i hZ k - affineCoord X i hX k‖ ≤ eta / ‖x i‖^2 ∧
        eta / ‖x i‖^2 ≤ eta / c^2 := by
  have he := n7StableNorm hx hz cross i (gap.trans_le hi)
  have hp := hc.trans_le hi
  have hX := (hx.mem i).mp (norm_pos_iff.mp hp)
  have hZ := (hz.mem i).mp (norm_pos_iff.mp (hp.trans_eq he.symm))
  refine ⟨he,hX,hZ,fun k => ⟨?_,div_le_div_of_nonneg_left heta (by positivity)
    (pow_le_pow_left₀ hc.le hi 2)⟩⟩
  apply (le_div_iff₀ (pow_pos hp 2)).mpr
  have eq : (affineCoord Z i hZ k - affineCoord X i hX k) * (x i * z i) =
      x i * z k - x k * z i := by
    rw [hz.chart i hZ k, hx.chart i hX k]
    ring
  have h := cross i k
  rw [← eq, norm_mul, norm_mul, he, ← sq] at h
  exact h

theorem n7ExponentialChartStability (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom) (i : I)
    (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (o : I → L) (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ f) o) :
    ∃ (j : I) (P : I × I → I × I → I → MvPolynomial (I ⊕ I ⊕ I) L) (C : ℝ),
      o j = 1 ∧ 1 ≤ C ∧ (∀ g u k m, ‖(P g u k).coeff m‖ ≤ C) ∧
      N7FamilyIdentity A f o j P ∧ N7CrossEstimate A f o C ∧
      ∃ c r δ c' : ℝ, 0 < c ∧ 0 < r ∧ 0 < δ ∧ δ < 1 ∧ c' = min c 1 ∧
        0 < c' ∧ c' ≤ 1 ∧ C * δ < c' ∧ C * δ < c ∧
        ∀ v : Fin d → L, ‖v‖ ≤ r →
        ∃ w : I → L, Normalized ((projectAmbient E L (exp v)).toMul.left ≫ f) w ∧
          w j = 1 ∧ (∀ k, ‖w k - o k‖ ≤ δ) ∧
          ∀ T : E.ambientPoints L,
            let X := (projectAmbient E L T).toMul.left ≫ f
            let Z := (projectAmbient E L (T + exp v)).toMul.left ≫ f
            (∃ x z : I → L, Normalized X x ∧ Normalized Z z) ∧
            (∀ x z : I → L, Normalized X x → Normalized Z z →
              (∀ a b, ‖x a * z b - x b * z a‖ ≤ C * δ) ∧
              {l | ‖x l‖ = 1} = {l | ‖z l‖ = 1} ∧
              ∀ l, c' ≤ ‖x l‖ → ‖z l‖ = ‖x l‖ ∧
                ∃ hX : inChart X l, ∃ hZ : inChart Z l, ∀ k,
                  ‖affineCoord Z l hZ k - affineCoord X l hX k‖ ≤ C * δ / ‖x l‖^2 ∧
                    C * δ / ‖x l‖^2 ≤ C * δ / (c')^2) ∧
            ∀ n : ℕ, 0 < n → n • T = 0 → inChart X i →
              inChart Z i ∧ ∀ z, Normalized Z z → c ≤ ‖z i‖ := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨j,P,C,hj,hC,coeff,ident,estimate,c,R,D,hc,hR,hD,hD1,_,disk⟩ :=
    n7FixedExponentialCross E f p cor dense M hf i exp he h0 o ho
  let c' := min c 1
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have h1 : c' ≤ 1 := min_le_right _ _
  have cp : 0 < C := zero_lt_one.trans_le hC
  let δ := min D ((c'/2)/C)
  have hd : 0 < δ := lt_min hD (div_pos (half_pos hc') cp)
  have small : δ < 1 := (min_le_left D ((c'/2)/C)).trans_lt hD1
  have gap : C * δ < c' := by
    refine (mul_le_mul_of_nonneg_left (min_le_right D ((c'/2)/C)) cp.le).trans_lt ?_
    rw [mul_div_cancel₀ _ cp.ne']
    exact half_lt_self hc'
  have hπ : Continuous (projectAmbient E L) := E.continuous_project
  have ht : Tendsto (fun v => projectAmbient E L (exp v)) (𝓝 0) (𝓝 0) := by
    have h := (hπ.continuousAt.comp (x := 0) he).tendsto
    rw [Function.comp_apply,h0,map_zero] at h
    exact h
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (normalized_near f (0 : A.pointsOver L) o ho δ hd))
  refine ⟨j,P,C,hj,hC,coeff,ident,estimate,c,min R (r/2),δ,c',hc,
    lt_min hR (half_pos hr),hd,small,rfl,hc',h1,gap,gap.trans_le (min_le_left _ _),?_⟩
  intro v hv
  have hv' : dist v 0 < r := by
    rw [dist_zero_right]
    exact (le_min_iff.mp hv).2.trans_lt (half_lt_self hr)
  obtain ⟨y,hy,close⟩ := near hv'
  obtain ⟨w,hw,hwj,nearw⟩ := Q484.AddBounds.renorm_close hy ho small close hj
  refine ⟨w,hw,hwj,nearw,?_⟩
  intro T X Z
  obtain ⟨_,_,_,_,old⟩ := disk v (le_min_iff.mp hv).1
  refine ⟨(old T).1,?_,(old T).2.2⟩
  intro x z hx hz
  have hz' : Normalized ((projectAmbient E L T + projectAmbient E L (exp v)).toMul.left ≫ f) z := by
    rw [← map_add]
    exact hz
  have cross := estimate (projectAmbient E L T) (projectAmbient E L (exp v))
    x w z hx hw hz' δ hd nearw
  refine ⟨cross,?_,n7StableAffine hx hz hc' (mul_nonneg cp.le hd.le) gap cross⟩
  ext l
  change ‖x l‖ = 1 ↔ ‖z l‖ = 1
  constructor
  · intro h
    exact (n7StableNorm hx hz cross l ((gap.trans_le h1).trans_eq h.symm)).trans h
  · intro h
    have reverse : ∀ a b, ‖z a * x b - z b * x a‖ ≤ C * δ := by
      intro a b
      rw [mul_comm (z a), mul_comm (z b)]
      exact cross b a
    exact (n7StableNorm hz hx reverse l ((gap.trans_le h1).trans_eq h.symm)).trans h

#print axioms n7ExponentialChartStability
end Q484.PackSeven
