import Q484.HeightFull.SingleKernel
import Mathlib.Analysis.Complex.Basic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open Q484.Geometry IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ]
  {S B : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S] [GrpObj B] [IsCommMonObj B]

theorem goodLineMul {E F : Type} [AddCommGroup E] [AddCommGroup F]
    (f : S ⟶ B) [IsMonHom f] (incl : schemeTorus K Unit ⟶ S)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback incl t f 1)
    (embed : schemePoints S (Over.mk (fieldSpecMap K L)) →+ E)
    (base : E →+ F) (exp : ℂ →+ F)
    (compat : ∀ y, mapFieldPoints (L := L) f y = 0 → base (embed y) = 0)
    (value : E → ℂ → ℂ) (unit : value 0 0 = 1)
    (axis : ∀ m : Additive Lˣ, value (embed (Additive.ofMul
      (unitPoint K L Unit (fun _ => m) ≫ incl))) 0 = algebraMap L ℂ (m.toMul : L))
    (D : ℂ → ℂ → ℂ)
    (mulValue : ∀ y x z w, exp z = base y → exp w = base x →
      value (y+x) (z+w) = value y z * value x w * D z w)
    (a b : Additive Lˣ) : unitPoint K L Unit (fun _ => a+b) ≫ incl =
      (unitPoint K L Unit (fun _ => a) ≫ incl) * (unitPoint K L Unit (fun _ => b) ≫ incl) := by
  let i : Additive Lˣ → schemePoints S (Over.mk (fieldSpecMap K L)) :=
    fun m => Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl)
  have hi (m) : mapFieldPoints (L := L) f (i m) = 0 := by
    apply Additive.toMul.injective
    change (unitPoint K L Unit (fun _ => m) ≫ incl) ≫ f = _
    rw [Category.assoc, sq.w, MonObj.comp_one, MonObj.comp_one]
    rfl
  have h (m) : exp 0 = base (embed (i m)) := by rw [map_zero, compat _ (hi m)]
  have hd : D 0 0 = 1 := by
    simpa [unit] using (mulValue 0 0 0 0 (by simp) (by simp)).symm
  let u : Over.mk (fieldSpecMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
    Over.homMk _ (Category.comp_id _)
  have hw : (i a + i b).toMul ≫ f = u ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
    rw [MonObj.comp_one]
    exact congrArg Additive.toMul (show mapFieldPoints (L := L) f (i a + i b) = 0 by
      rw [map_add, hi, hi, add_zero])
  obtain ⟨z,hz⟩ := unitPoint_bijective.surjective (sq.lift _ _ hw)
  have he : i (z ()) = i a + i b := by
    apply Additive.toMul.injective
    change unitPoint K L Unit (fun _ => z ()) ≫ incl = _
    rw [show (fun _ : Unit => z ()) = z by funext j; cases j; rfl, hz, sq.lift_fst]
  have ha (m) : value (embed (i m)) 0 = algebraMap L ℂ (m.toMul : L) := axis m
  have hv := mulValue _ _ _ _ (h a) (h b)
  rw [← map_add, ← he, add_zero, ha, ha, ha, hd, mul_one, ← map_mul] at hv
  have hm : z () = a + b := by
    apply Additive.toMul.injective
    apply Units.ext
    exact (algebraMap L ℂ).injective hv
  rw [hm] at he
  exact congrArg Additive.toMul he

end Q484.Height
