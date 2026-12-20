import Q484.Unnumbered.Jac
import Q484.Curve.StollImmersedSimple

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : Over (Spec (.of k)))
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]

theorem jac_algebraic_tangent (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (bot : stollFixed A Γ L = ⊥)
    (x : fieldSource k ⟶ C) (v : lieSpace C x) (hv : v ≠ 0)
    (c : ℕ → Fin n → K) (h0 : c 0 = 0)
    (w : Fin n → k) (h1 : c 1 = algebraMap k K ∘ w)
    (first : invariantTangent ((lieParameterEquiv A chart good).symm w) =
      (invariantTangent v ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f))
    {Index : Type} [Fintype Index] (d b m rank : ℕ)
    (hg : n = Fintype.card Index * d * (b * d))
    (hr : rank = Fintype.card Index * d * (m * d)) (gap : rank + 2 ≤ n) :
    annihilatorIdeal (Submodule.span K (L '' (Γ : Set A.points))) c =
      RingHom.ker (PowerSeries.constantCoeff (R := K)) := by
  let embed : (Fin n → k) →+ (Fin n → K) :=
    { toFun := fun z => algebraMap k K ∘ z
      map_zero' := by ext j; simp
      map_add' := by intro u v; ext j; simp }
  have fixed : ∀ z, embed z ∈ Submodule.span K (L '' (Γ : Set A.points)) → z = 0 := by
    intro z h
    have hz : z ∈ stollFixed A Γ L := h
    rw [bot] at hz
    exact hz
  apply jac_local_reduced (Index := Index) _ c (by rw [h0]; exact Submodule.zero_mem _) embed fixed d b m n rank hg hr gap
  left
  refine ⟨w,h1,?_⟩
  intro hz
  rw [hz,map_zero,show invariantTangent (0 : lieSpace A.variety A.origin) = 1 from
    Over.OverMorphism.ext (tangentPoint_zero_vector A)] at first
  apply hv
  apply tangentPoint_injective
  apply (cancel_mono f.left).mp
  exact congrArg (fun z : dualFieldSource k ⟶ A.variety => z.left) (div_eq_one.mp first.symm)
end Q484.Curve
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module Filter Topology
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

theorem jac_algebraic_analytic {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {n : ℕ} (C : Over (Spec (.of k)))
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (basis : Basis (Fin n) k (lieSpace A.variety A.origin))
    (Γ : AddSubgroup A.points) (q : ℕ) [Fact q.Prime] [Algebra k (PadicComplex q)]
    (bot : stollFixed A Γ (A.basisLog basis q (PadicComplex q)) = ⊥)
    (x : fieldSource k ⟶ C) :
    let H := cpBasisLog A basis q
    let N := A.basisLog basis q (PadicComplex q)
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex q → (Over.mk (fieldSpecMap k (PadicComplex q)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B),
        y 0 = fieldPointArrow k (PadicComplex q) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))

          (localIntegralTaylor g) = RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex q)) := by
  intro H N
  obtain ⟨B,hB,hx,y,hy,h0,analytic,b,hb,irr,ha,ord⟩ :=
    stoll_immersed_simple C hd A f basis Γ q bot x
  exact ⟨B,hB,hx,y,hy,h0,analytic,b,hb,irr,ha,jac_parameter_ideal _ ord⟩

end Q484.Curve
