import JMapSevenN6Grid
import JMapSevenN6OriginalDeltaLocalization
import Q484.ChartFull.FixedGrid

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Projection
open ProjectiveChart Q484.ChartFull
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/- N6Jet 在 fixed_grid 调用之前，以 n6Grid 返回的 eq、denseD、u、hu、G 的满射
   和 N6GridCut 的 f、hf 实例化本引理。消去 W 后取 N6DenseAtlas 对 E 的 s、hs，
   其 q、hq、SectionBounds 及原点条件、characterSection84 和原指数参数直接
   传给 fixed_grid。用 (k • P).toMul、hx、haff、hgen 和同一 f、none、hf，
   保留原 N6MarkedGrid 的坏集，不另选图。 -/
theorem n6FixedChartJetInputs {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A) {r m : ℕ} {H : Type}
    (e : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion e] (i : Fin r)
    (W : A.variety.left.Opens) (eq : e ⁻¹ᵁ U K i = W)
    (δ : Γ(A.variety.left,W)) (p : H → Γ(A.variety.left,W))
    (w : Fin m → Γ(A.variety.left,W))
    (u : Γ(A.variety.left,A.variety.left.basicOpen δ))
    (s : W.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = W.ι)
    (P : E.points) (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) P).toMul))
    (f : A.variety.left ⟶ space (Veronese.Coord (Fin r)) K)
    (hf : f ⁻¹ᵁ U K none = A.variety.left.basicOpen δ)
    (denseD : Dense (A.variety.left.basicOpen δ : Set A.variety.left)) :
    let D := A.variety.left.basicOpen δ
    let ρ := A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op
    let G := Sum.elim (fun k => ρ (p k)) (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
    let hW : IsAffineOpen W := eq ▸ (affine_U K i).preimage e
    ρ δ * u = 1 → Function.Surjective (MvPolynomial.aeval (R := K) G) →
    ∃ k : ℤ, pointSupport E.total (k • P).toMul ∈ E.projection.left ⁻¹ᵁ D ∧
      IsAffineOpen (E.projection.left ⁻¹ᵁ D) ∧
      Function.Surjective (MvPolynomial.aeval (R := K)
        (totalCoords E hW δ s hs (localizedFamily δ p w))) ∧
      f ⁻¹ᵁ U K none = D := by
  subst W
  intro D ρ G hW hu hG
  obtain ⟨_,_,_,_,_,_,onto⟩ :=
    n6OriginalDeltaLocalization A.variety hW δ p w u hu hG
  have hn : Nonempty D := by
    letI : Nonempty A.variety.left := ⟨pointSupport A.variety A.origin⟩
    obtain ⟨x,hx⟩ := denseD.nonempty
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨k,hx⟩ := receiving_multiple E P hdense D hn
  exact ⟨k,hx,total_affine_basic E hW δ,
    totalCoords_surjective E hW δ s hs (localizedFamily δ p w) onto,hf⟩

#print axioms n6FixedChartJetInputs
end Q484.Projection
