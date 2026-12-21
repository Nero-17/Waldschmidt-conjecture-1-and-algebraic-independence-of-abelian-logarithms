import Q484.HeightFull.ActionProduct
import Q484.HeightFull.ActionKernel
import Q484.HeightFull.ActionLocalSections
import Q484.HeightFull.SingleKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus WeierstrassCurve.Affine
attribute [local instance] weierstrassKernelUnits
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096
variable {K I L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    [LinearOrder I] [Fintype I]
    {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
    {S : PairIndex I → Over (Spec (.of K))}
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]

local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "T" => Over.mk (fieldSpecMap K L)

theorem action_assemble (W : WeierstrassCurve.Affine K)
    (f : ∀ j, S j ⟶ B) [∀ j, IsMonHom (f j)]
    (E : PairIndex I → Over B.left) (zero : ∀ j, B.left ⟶ (E j).left)
    (punctured : ∀ j, Over.mk (f j).left ⟶ E j) [∀ j, IsOpenImmersion (punctured j).left]
    (complement : ∀ j, Set.range (punctured j).left = (Set.range (zero j))ᶜ)
    (charts : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (rigid : ∀ j, schemeTorus K Unit ≅ pullback (f j) (1 : O ⟶ B))
    (law : ∀ j, actionKernelLaw (f j) (rigid j))
    (identify : schemePoints B T ≃+ Point (W.baseChange L))
    (P : I → W.Point) (a : I → (O ⟶ B))
    (ha : ∀ i, identify (Additive.ofMul (fieldPointArrow K L ≫ a i)) =
      weierstrassBasePoint W L (P i)) :
    ∃ (G : Over (Spec (.of K))) (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S)),
      IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f) ∧
    ∃ (_ : GrpObj G) (_ : IsCommMonObj G)
      (_ : ∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => B) i))
      (_ : ∀ j, IsMonHom (v ≫ Pi.π S j))
      (R : schemePoints G O),
    let incl := fun j => actionKernelIncl (f j) (rigid j)
    (∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι) ∧
    (∀ j, IsPullback (incl j) (lineBase _) (f j) 1) ∧
    (∀ j (x y : Additive Lˣ), unitPoint K L Unit (fun _ => x+y) ≫ incl j =
      (unitPoint K L Unit (fun _ => x) ≫ incl j) * (unitPoint K L Unit (fun _ => y) ≫ incl j)) ∧
    ((fun k => identify (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R))) =
      fun i => weierstrassBasePoint W L (P i)) ∧
    ∃ incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) T,
      (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) ∧
      (∀ j, Function.Surjective (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j)))) ∧
      (∀ j, Function.Injective (incMap j)) ∧
      (∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y) ∧
      ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z := by
  have sections := fun j => action_local_sections (f j) (punctured j) (complement j) (charts j)
  have kernel := fun j => actionKernel_pullback (f j) (rigid j)
  have mul := fun j => actionKernel_mul (L := L) (f j) (rigid j) (law j)
  obtain ⟨G,u,v,sq,hG,hcomm,hu,hv⟩ := actionProduct_exists f
  choose y hy using fun j : PairIndex I =>
    local_section_surjective (𝟙 (Spec (.of K))) (f j) (sections j) (a j.val.1)
  obtain ⟨R,hR,_⟩ := actionProduct_mark f u v sq a y hy
  refine ⟨G,u,v,sq,hG,hcomm,hu,hv,R,sections,kernel,mul,?_,?_⟩
  · funext i
    refine Eq.trans ?_ (ha i)
    apply congrArg identify
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ R.toMul) ≫ u ≫ Pi.π (fun _ : I => B) i =
      fieldPointArrow K L ≫ a i
    rw [Category.assoc,hR]
  · choose incMap hi surj inj hex inc using fun j =>
      single_kernel_fields W identify (f j) (sections j) _ _ (kernel j) (mul j)
    exact ⟨incMap,hi,surj,inj,hex,fun l g j => inc j l g⟩

#print axioms action_assemble
end Q484.Height
