import Q484.Geometry.Milne
import Q484.Rank.PolarKernel
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K]

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false in
theorem tower1859FiberOver (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (A : AbelianVariety K) (milne : A.MilneFiniteFlat) (n : ℕ) (hn : 0 < n) :
    Finite {x : A.pointsOver Ω // n • x = 0} := by
  let H := {x : A.pointsOver Ω // n • x = 0}
  obtain ⟨hf, _⟩ := milne n hn
  let π := pullback.snd (A.multiplication n).left (0 : A.pointsOver Ω).toMul.left
  let liftPoint (x : H) : Spec (.of Ω) ⟶
      pullback (A.multiplication n).left (0 : A.pointsOver Ω).toMul.left :=
    pullback.lift x.val.toMul.left (𝟙 _) (by
      rw [Category.id_comp]
      have he := A.multiplication_apply (n : ℤ) x.val
      rw [natCast_zsmul, show n • x.val = 0 from x.property] at he
      exact congrArg (fun f => f.left) he)
  have hs (x : H) : liftPoint x ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  let z := IsLocalRing.closedPoint Ω
  have : IsFinite π := by unfold π; infer_instance
  let _ : Finite (π ⁻¹' {z}) := (π.finite_preimage_singleton z).to_subtype
  let ev : H → π ⁻¹' {z} := fun x => ⟨liftPoint x z, by
    change (liftPoint x ≫ π) z = z
    rw [hs]; rfl⟩
  apply Finite.of_injective ev
  intro x y he
  have eq := ext_of_apply_closedPoint_eq π (hs x) (hs y) (congrArg Subtype.val he)
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  simpa only [liftPoint, pullback.lift_fst] using
    congrArg (fun f => f ≫ pullback.fst (A.multiplication n).left
      (0 : A.pointsOver Ω).toMul.left) eq

theorem tower1859Fiber (A : AbelianVariety K) (h : A.MilneFiniteFlat)
    (n : ℕ) (hn : 0 < n) :
    Finite {x : A.points // n • x = 0} := by
  let Ω := AlgebraicClosure K
  letI : Finite {x : A.pointsOver Ω // n • x = 0} := tower1859FiberOver Ω A h n hn
  let e := restrictPoints A.variety (fieldPointArrow K Ω)
  let f : {x : A.points // n • x = 0} → {x : A.pointsOver Ω // n • x = 0} :=
    fun x => ⟨e x.val, by rw [← map_nsmul,x.property,map_zero]⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  apply fieldPoints_injective K Ω A.variety
  exact congrArg (fun z : {x : A.pointsOver Ω // n • x = 0} => z.val) he

#print axioms tower1859Fiber
end Q484.Curve
