import Q484.ChartFull.External
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ChartFull
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

theorem characterSection84_of_fanWan84 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (fw : fanWan84 A emb i q) : characterSection84 E emb i q := by
  unfold characterSection84
  intro V hV coord g he hq hbase s hs n e exp hexp onto ker f han hg
  by_cases hp : Nonempty (Γ(A.variety.left,V) →ₐ[K] ℂ)
  · obtain ⟨c,hc⟩ := fw he hbase hq hp n f han hg
    refine ⟨c, ?_⟩
    filter_upwards [hc] with b hb
    intro R M hR hM
    obtain ⟨C,hC,hj⟩ := hb R M hR hM
    refine ⟨C,hC,?_⟩
    filter_upwards [hj] with j h
    intro m L hL hm eta H
    obtain ⟨a,ha,he'⟩ := h m L hL hm
    refine ⟨a,ha,?_⟩
    intro φ hφ
    rw [mul_div_cancel_right₀ _ (pow_ne_zero (M j) (frame_ne coord φ))]
    exact he' φ hφ
  · refine ⟨0, Eventually.of_forall fun b R M _ _ => ⟨1,one_pos,?_⟩⟩
    refine Eventually.of_forall ?_
    intro j m L hL hm eta H
    exact ⟨0, fun φ => (hp ⟨φ⟩).elim, fun φ => (hp ⟨φ⟩).elim⟩
end Q484.ChartFull

