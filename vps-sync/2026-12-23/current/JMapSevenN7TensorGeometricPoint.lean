import JMapSevenN7ChartTensorGenerators
import JMapSevenN7ChartPointRealization
import N7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem n7EvalGeneratedExt {M L S I : Type} [Field M] [Field L] [CommRing S]
    [Algebra M L] [Algebra M S] (d : I → S)
    (gen : Function.Surjective (MvPolynomial.aeval (R := M) d))
    (φ ψ : S →ₐ[M] L) (h : ∀ k, φ (d k) = ψ (d k)) : φ = ψ := by
  apply AlgHom.ext
  intro s
  obtain ⟨q,rfl⟩ := gen s
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply, funext h]

/-- Evaluation extends the given point on the entire original section ring.
The two projections recover the field map and that very point. -/
theorem n7TensorGeometricPoint {K : Type} [Field K]
    (M L : Type) [Field M] [NormedField L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L]
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j : I)
    (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j) :
    let V := f ⁻¹ᵁ U K j
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let B := Γ(A.variety.left,V)
    let S := M ⊗[K] B
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let p := pullback.fst (fieldSpecMap K M) A.variety.hom
    let q := pullback.snd (fieldSpecMap K M) A.variety.hom
    let W := q ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    let coords := fun ψ : S →ₐ[M] L => ∀ k, ψ ((1 : M) ⊗ₜ[K] d k) =
      affineCoord (P.toMul.left ≫ f) j h k
    let legs := fun e : Spec (.of S) ≅ W.toScheme =>
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) ∧
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec
    (∃! ψ : S →ₐ[M] L, coords ψ) ∧ (∃! e, legs e) ∧
    ∀ ψ : S →ₐ[M] L, coords ψ →
      (∀ b : B, ψ (inc b) = ambientEval V P.toMul h b) ∧
      ∀ e : Spec (.of S) ≅ W.toScheme, legs e →
        let point := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.hom ≫ W.ι
        point ≫ p = fieldSpecMap M L ∧ point ≫ q = P.toMul.left := by
  intro V hV B S d p q W inc coords legs
  let φ : B →ₐ[K] L := ambientEval V P.toMul h
  let ψ₀ : S →ₐ[M] L := Algebra.TensorProduct.lift (Algebra.ofId M L) φ
    (fun _ _ => Commute.all _ _)
  have eval (b : B) : ψ₀ (inc b) = φ b := by
    change Algebra.TensorProduct.lift (Algebra.ofId M L) φ (fun _ _ => Commute.all _ _)
      ((1 : M) ⊗ₜ[K] b) = φ b
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  have hc : coords ψ₀ := fun k =>
    (eval (d k)).trans (Q484.AddGraph.chartEval f j P.toMul h k)
  have unique (ψ : S →ₐ[M] L) (hψ : coords ψ) : ψ = ψ₀ :=
    n7EvalGeneratedExt (fun k => (1 : M) ⊗ₜ[K] d k)
      (n7ChartTensorGenerators M A f hproj j).2.2 ψ ψ₀
      (fun k => (hψ k).trans (hc k).symm)
  refine ⟨⟨ψ₀,hc,unique⟩,(n7TensorOpenCoordinates M A f hproj j).1,?_⟩
  intro ψ hψ
  have hb (b : B) : ψ (inc b) = φ b := by rw [unique ψ hψ,eval]
  refine ⟨hb,?_⟩
  intro e he point
  obtain ⟨hp,hq⟩ := he
  constructor
  · unfold point
    rw [Category.assoc,Category.assoc,hp,← Spec.map_comp]
    unfold fieldSpecMap
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun a => ψ.commutes a)
  · have comp : CommRingCat.ofHom inc.toRingHom ≫ CommRingCat.ofHom ψ.toRingHom =
        CommRingCat.ofHom φ.toRingHom := by
      apply CommRingCat.hom_ext
      exact RingHom.ext hb
    unfold point
    rw [Category.assoc,Category.assoc,hq,← Category.assoc,← Spec.map_comp,comp]
    exact ambientEval_fromSpec V P.toMul h hV

#print axioms n7TensorGeometricPoint
end Q484.PackSeven
