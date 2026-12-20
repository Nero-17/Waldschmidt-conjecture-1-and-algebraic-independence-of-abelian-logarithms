import Q484.HeightFull.VectorPairScale
import Q484.Geometry.AdaptedParameters
import Q484.AddSection.Eval

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem vectorOriginEval {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    {U V W : Over (Spec (.of K))} (a : W ⟶ U) (b : W ⟶ V)
    (t : schemePoints E.total U) (r : schemePoints E.total V)
    (D : Fin E.degree → Γ(W.left, ⊤)) (v : Fin E.degree → Γ(U.left, ⊤))
    (g : Fin E.degree → Γ(V.left, ⊤)) (c : Fin E.degree → K) (u : Γ(V.left, ⊤))
    (hD : restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D)
    (h : ∀ i, (D i - a.left.appTop (v i) - b.left.appTop (g i)) * b.left.appTop u =
        baseConstant W (c i))
    (d : Fin E.degree) (hn : algebraMap K ℂ (c d) ≠ 0)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ W) :
    restrictPoints E.total (x ≫ a) (t - E.kernel U v) - restrictPoints E.total (x ≫ b) r =
      vectorPairMap E (algebraMap K ℂ) c
        (ev (x ≫ b) (g d) / algebraMap K ℂ (c d) + 1 / ev (x ≫ b) u) := by
  have const (k : K) : ev x (baseConstant W k) = algebraMap K ℂ k := by
    rw [← (ev x).commutes k]
    change ev x (baseConstant W k) = ev x (W.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k))
    erw [Scheme.Hom.appLE_eq_app W.hom (U := ⊤)]
    rfl
  have he := congrArg (ev x) (h d)
  rw [map_mul,map_sub,map_sub,const] at he
  have hu := right_ne_zero_of_mul (he.trans_ne hn)
  have huv : ev (x ≫ b) u = ev x (b.left.appTop u) := rfl
  have hgv : ev (x ≫ b) (g d) = ev x (b.left.appTop (g d)) := rfl
  let R := fun j => D j - a.left.appTop (v j)
  have hd : restrictPoints E.total a (t - E.kernel U v) - restrictPoints E.total b r =
      E.kernel W R := by
    rw [map_sub,sub_right_comm,hD,E.natural,← map_sub]
    rfl
  have hx := congrArg (restrictPoints E.total x) hd
  rw [map_sub,E.natural] at hx
  have comp {T : Over (Spec (.of K))} (f : W ⟶ T) (p : schemePoints E.total T) :
      restrictPoints E.total (x ≫ f) p = restrictPoints E.total x (restrictPoints E.total f p) :=
    congrArg Additive.ofMul (Category.assoc x f p.toMul)
  rw [comp,comp,hx,huv,hgv]
  change E.kernel (Over.mk (fieldSpecMap K ℂ)) _ = E.kernel (Over.mk (fieldSpecMap K ℂ)) (fun j => (Scheme.ΓSpecIso (.of ℂ)).inv
    (algebraMap K ℂ (c j) * _))
  apply congrArg (E.kernel (Over.mk (fieldSpecMap K ℂ)))
  funext j
  have hj : j = d := by apply Fin.ext; omega
  subst j
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id
    (x.left.appTop (R d))).symm.trans ?_
  apply congrArg (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  change ev x (D d - a.left.appTop (v d)) = _
  rw [map_sub,mul_add,mul_div_cancel₀ _ hn,mul_one_div]
  exact sub_eq_iff_eq_add'.mp ((eq_div_iff hu).mpr he)

#print axioms vectorOriginEval
end Q484.HeightFull
