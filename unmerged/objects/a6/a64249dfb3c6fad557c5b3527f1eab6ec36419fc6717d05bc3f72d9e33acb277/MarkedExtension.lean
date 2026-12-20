import Q484.HeightFull.ProductExtension
import Q484.HeightFull.GeometricKernel
import Q484.HeightFull.LineMarks
import Q484.HeightFull.LineComplement
import Q484.HeightFull.TorusGalois
import Q484.Division.Fiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

variable {K F I J : Type} [Field K] [Field F] [Algebra K F] [Finite J]
  {G Z B : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [GrpObj B] [IsCommMonObj B]

theorem marked_product_extension (π : G ⟶ Z) (L : J → Over Z.left)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    [∀ j, GrpObj (lineFactor Z (L j))] [∀ j, IsCommMonObj (lineFactor Z (L j))]
    [∀ j, IsMonHom (lineProjection Z (L j))]
    (incl : ∀ j, schemeTorus K Unit ⟶ lineFactor Z (L j))
    (sq : ∀ j, IsPullback (incl j) (lineBase _) (lineProjection Z (L j)) 1)
    (mul : ∀ j (a b : Additive Fˣ), unitPoint K F Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K F Unit (fun _ => a) ≫ incl j) * (unitPoint K F Unit (fun _ => b) ≫ incl j))
    (pr : I → (Z ⟶ B)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => B) Z pr))
    (E : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (inc : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (inc j).left]
    (complement : ∀ j, Set.range (inc j).left = (Set.range (zero j))ᶜ)
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (a : I → schemePoints B (Over.mk (𝟙 (Spec (.of K)))))
    (u : ∀ j, Over.mk (𝟙 (Spec (.of K))) ⟶ lineFactor Z (L j))
    (hu : ∀ j s, u j ≫ lineProjection Z (L j) ≫ pr s = (a s).toMul) :
    ∃ _ : GrpObj G, IsCommMonObj G ∧ IsMonHom π ∧ (∀ j, IsMonHom (lineComponent π (lp j))) ∧
      ∃ (c : schemeTorus K J ⟶ G) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
        (i : (J → Additive Fˣ) →+ fieldRows G F) (p : fieldRows G F →+ (I → fieldRows B F)),
        IsPullback c (lineBase _) π 1 ∧
        (∀ j, c ≫ lineComponent π (lp j) = torusProjection K J j ≫ incl j) ∧
        (∀ j, R.toMul ≫ lineComponent π (lp j) = u j) ∧
        (∀ z, (i z).toMul = unitPoint K F J z ≫ c) ∧
        (∀ x s, (p x s).toMul = x.toMul ≫ π ≫ pr s) ∧
        Function.Injective i ∧ Function.Surjective p ∧ (∀ y, p y = 0 ↔ ∃ z, i z = y) ∧
        (∀ (σ : F ≃ₐ[K] F) x, p (σ • x) = σ • p x) ∧
        (∀ (σ : F ≃ₐ[K] F) z, σ • i z = i (fun j =>
          Additive.ofMul (Units.map σ.toRingEquiv.toRingHom.toMonoidHom (z j).toMul))) ∧
        p (restrictPoints G (fieldPointArrow K F) R) =
          fun s => restrictPoints B (fieldPointArrow K F) (a s) := by
  obtain ⟨grp,comm,proj,comp,c,hc,hpr,i,hi⟩ := product_extension π L lp lf incl sq
    (unitPoint K F J) (fun a => unitPoint K F Unit (fun _ => a)) (unitPoint_projection K F J) mul
  obtain ⟨R,⟨hr,hu'⟩,_⟩ := lineProduct_vector π L lp lf pr fan a u hu
  let p : fieldRows G F →+ (I → fieldRows B F) := AddMonoidHom.pi fun s =>
    mapFieldPoints (π ≫ pr s)
  have hp (x : fieldRows G F) (s : I) : (p x s).toMul = x.toMul ≫ π ≫ pr s := rfl
  obtain ⟨inj,sur,ex⟩ := geometric_kernel π pr fan
    (line_complement_product_sections π E L zero hz inc complement lp lf charts)
    c _ hc i p hi hp
  refine ⟨grp,comm,proj,comp,c,R,i,p,hc,hpr,hu',hi,hp,inj,sur,ex,?_,?_,?_⟩
  · exact fun σ x => funext fun s => mapFieldPoints_smul (π ≫ pr s) σ x
  · intro σ z
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (i z).toMul = _
    rw [hi,hi,← Category.assoc,unitPoint_galois]
  · funext s
    apply Additive.toMul.injective
    rw [hp]
    change (fieldPointArrow K F ≫ R.toMul) ≫ π ≫ pr s = fieldPointArrow K F ≫ (a s).toMul
    rw [Category.assoc,hr]

end Q484.Height
