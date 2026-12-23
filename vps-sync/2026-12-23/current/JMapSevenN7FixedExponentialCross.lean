import JMapSevenN7CrossUniformAllCharts
import Q484.Main.ExponentialDisk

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

private theorem n7FixedPivot {f : Spec (.of L) ⟶ space I K} {x : I → L}
    (hx : Normalized f x) (s : I) (hs : x s = 1) :
    ∃ h : n7GraphOpen f s, (fun k => n7GraphCoord f s h k) = x := by
  have h := (hx.mem s).mp (by rw [hs]; exact one_ne_zero)
  refine ⟨h,funext fun k => ?_⟩
  have a := hx.chart s h k
  rw [hs,one_mul] at a
  exact a.symm

private theorem n7FixedProduct (f : A.variety.left ⟶ space I K)
    (o : I → L) (j : I) (P : I × I → I × I → I → MvPolynomial (I ⊕ I ⊕ I) L)
    (ident : N7FamilyIdentity A f o j P)
    (X Y : A.pointsOver L) (x w z : I → L)
    (hx : Normalized (X.toMul.left ≫ f) x) (hw : Normalized (Y.toMul.left ≫ f) w)
    (hz : Normalized ((X+Y).toMul.left ≫ f) z) (hwj : w j = 1)
    (s r : I) (hs : x s = 1) (hr : z r = 1) (a b : I) :
    x a * z b - x b * z a =
      ∑ k, MvPolynomial.eval (Sum.elim x (Sum.elim w z)) (P (s,r) (a,b) k) * (w k - o k) := by
  obtain ⟨xs,ex⟩ := n7FixedPivot hx s hs
  obtain ⟨wj,ew⟩ := n7FixedPivot hw j hwj
  obtain ⟨zr,ez⟩ := n7FixedPivot hz r hr
  let t : n7_graph_pairs A f s j r L := ⟨(X,Y),xs,wj,zr⟩
  have eq := ident (s,r) t a b
  let xx := fun k => n7GraphCoord (X.toMul.left ≫ f) s xs k
  let ww := fun k => n7GraphCoord (Y.toMul.left ≫ f) j wj k
  let zz := fun k => n7GraphCoord ((X+Y).toMul.left ≫ f) r zr k
  change xx a * zz b - xx b * zz a =
    ∑ k, MvPolynomial.eval (Sum.elim xx (Sum.elim ww zz)) (P (s,r) (a,b) k) *
      (ww k - o k) at eq
  change xx = x at ex
  change ww = w at ew
  change zz = z at ez
  rwa [ex,ew,ez] at eq

/-- A prescribed normalization at the origin fixes the family independently
of the torsion estimate. The near-zero representative is common to all T. -/
theorem n7FixedExponentialCross (E : VectorExtension A)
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
      ∃ c r δ : ℝ, 0 < c ∧ 0 < r ∧ 0 < δ ∧ δ < 1 ∧ C * δ < c ∧
        ∀ v : Fin d → L, ‖v‖ ≤ r →
        ∃ w : I → L, Normalized ((projectAmbient E L (exp v)).toMul.left ≫ f) w ∧
          w j = 1 ∧ (∀ k, ‖w k - o k‖ ≤ δ) ∧
          ∀ T : E.ambientPoints L,
            let X := (projectAmbient E L T).toMul.left ≫ f
            let Z := (projectAmbient E L (T + exp v)).toMul.left ≫ f
            (∃ x z : I → L, Normalized X x ∧ Normalized Z z) ∧
            (∀ x z : I → L, Normalized X x → Normalized Z z →
              (∀ s t : I, x s = 1 → z t = 1 → ∀ a b : I,
                x a * z b - x b * z a =
                  ∑ k, MvPolynomial.eval (Sum.elim x (Sum.elim w z))
                    (P (s,t) (a,b) k) * (w k - o k)) ∧
              ∀ a b : I, ‖x a * z b - x b * z a‖ ≤ C * δ ∧
                ‖x a * z b - x b * z a‖ < c) ∧
            ∀ n : ℕ, 0 < n → n • T = 0 → inChart X i →
              inChart Z i ∧ ∀ z, Normalized Z z → c ≤ ‖z i‖ := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨j,hj,P,C,hC,coeff,ident,estimate⟩ := n7CrossUniformAllCharts A f hf p o ho
  obtain ⟨c,R,hc,hR,disk⟩ :=
    exp_disk E f p cor dense M hf (n7TranslationCross A f hf p) i exp he h0
  have cp : 0 < C := zero_lt_one.trans_le hC
  let δ := min (1/2 : ℝ) ((c/2)/C)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hc) cp)
  have small : δ < 1 := (min_le_left (1/2 : ℝ) ((c/2)/C)).trans_lt (by norm_num)
  have gap : C * δ < c := by
    refine (mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℝ) ((c/2)/C)) cp.le).trans_lt ?_
    rw [mul_div_cancel₀ _ cp.ne']
    exact half_lt_self hc
  have hπ : Continuous (projectAmbient E L) := E.continuous_project
  have ht : Tendsto (fun v => projectAmbient E L (exp v)) (𝓝 0) (𝓝 0) := by
    have h := (hπ.continuousAt.comp (x := 0) he).tendsto
    rw [Function.comp_apply,h0,map_zero] at h
    exact h
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (normalized_near f (0 : A.pointsOver L) o ho δ hd))
  refine ⟨j,P,C,hj,hC,coeff,ident,estimate,c,min R (r/2),δ,hc,
    lt_min hR (half_pos hr),hd,small,gap,?_⟩
  intro v hv
  have hv' : dist v 0 < r := by
    rw [dist_zero_right]
    exact (le_min_iff.mp hv).2.trans_lt (half_lt_self hr)
  obtain ⟨y,hy,close⟩ := near hv'
  obtain ⟨w,hw,hwj,nearw⟩ := Q484.AddBounds.renorm_close hy ho small close hj
  refine ⟨w,hw,hwj,nearw,?_⟩
  intro T X Z
  obtain ⟨x₀,hx₀⟩ := normalized_exists X
  obtain ⟨z₀,hz₀⟩ := normalized_exists Z
  refine ⟨⟨x₀,z₀,hx₀,hz₀⟩,?_,disk v (le_min_iff.mp hv).1 T⟩
  intro x z hx hz
  have hz' : Normalized (((projectAmbient E L T + projectAmbient E L (exp v))).toMul.left ≫ f) z := by
    rw [← map_add]
    exact hz
  refine ⟨n7FixedProduct f o j P ident (projectAmbient E L T)
    (projectAmbient E L (exp v)) x w z hx hw hz' hwj,?_⟩
  intro a b
  have bound := estimate (projectAmbient E L T) (projectAmbient E L (exp v)) x w z hx hw hz' δ hd nearw a b
  exact ⟨bound,bound.trans_lt gap⟩

#print axioms n7FixedExponentialCross
end Q484.PackSeven
