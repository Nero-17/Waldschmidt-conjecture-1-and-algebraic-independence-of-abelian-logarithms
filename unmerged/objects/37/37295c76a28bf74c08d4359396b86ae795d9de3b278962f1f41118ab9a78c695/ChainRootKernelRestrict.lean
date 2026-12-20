import Q484.SingleCrystal.ChainRootKernelGround
import Q484.HeightFull.MarkedUnitOrbitNatural
open Q484.HeightFull
import Q484.Height.SchemeFibre
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.Height Q484.Crystal
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K]
  {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
  {H : PairIndex I → Over (Spec (.of K))}
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]


theorem chainGroundBijective (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] :
    Function.Bijective (restrictPoints A (fieldPointArrow K K)) := by
  have hid : fieldSpecMap K K = 𝟙 _ := by
    change Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
    simp
  let d : Over.mk (𝟙 (Spec (.of K))) ⟶ Over.mk (fieldSpecMap K K) :=
    Over.homMk (𝟙 _) (by change 𝟙 _ ≫ fieldSpecMap K K = 𝟙 _; rw [Category.id_comp,hid])
  have hd : fieldPointArrow K K ≫ d = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change fieldSpecMap K K ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,hid]
  refine ⟨fieldPoints_injective K K A,fun x => ⟨restrictPoints A d x,?_⟩⟩
  change Additive.ofMul (fieldPointArrow K K ≫ d ≫ x.toMul) = x
  rw [← Category.assoc,hd,Category.id_comp]
  rfl

theorem chainGroundRestrict (F : Type) [Field F] [Algebra K F]
    (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    (x : schemePoints A (Over.mk (𝟙 (Spec (.of K))))) :
    towerPoints K K F A (restrictPoints A (fieldPointArrow K K) x) =
      restrictPoints A (fieldPointArrow K F) x := by
  have h : towerArrow K K F ≫ fieldPointArrow K K = fieldPointArrow K F := by
    apply Over.OverMorphism.ext
    change fieldSpecMap K F ≫ fieldSpecMap K K = fieldSpecMap K F
    change fieldSpecMap K F ≫ Spec.map (𝟙 (CommRingCat.of K)) = _
    simp
  change Additive.ofMul (towerArrow K K F ≫ fieldPointArrow K K ≫ x.toMul) = _
  rw [← Category.assoc,h]
  rfl

theorem chainGroundKer {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    (f : A ⟶ B) [IsMonHom f] :
    ∃ e : (markedGroundMap f).ker ≃+ (mapFieldPoints (L:=K) f).ker,
      ∀ x, (e x).val = restrictPoints A (fieldPointArrow K K) x.val := by
  let t := ((restrictPoints A (fieldPointArrow K K)).comp (markedGroundMap f).ker.subtype).codRestrict
    (mapFieldPoints (L:=K) f).ker (by
      intro x
      change mapFieldPoints f (restrictPoints A (fieldPointArrow K K) x.val) = 0
      rw [← markedOrbitNatural,show markedGroundMap f x.val = 0 from x.property,map_zero])
  have ht : Function.Bijective t := by
    refine ⟨fun x y h => Subtype.ext ((chainGroundBijective A).1 (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := (chainGroundBijective A).2 y.val
    have hx₀ : markedGroundMap f x = 0 := by
      apply (chainGroundBijective B).1
      rw [markedOrbitNatural,hx,map_zero]
      exact y.property
    exact ⟨⟨x,hx₀⟩,Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective t ht,fun _ => rfl⟩

theorem chainRootKernelRestrict
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (f : ∀ j, H j ⟶ B) [∀ j, IsMonHom (f j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a) :
    ∃ κ₀ : ∀ j, (markedGroundMap (f j)).ker ≃+ Additive Kˣ,
      (∀ j a, restrictPoints (H j) (fieldPointArrow K K) ((κ₀ j).symm a).val = curveTorusInjection K mul (inc j) a) ∧
      ∀ (F : Type) [Field F] [Algebra K F]
        (κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ),
        (∀ j a, ((κ j).symm a).val = curveTorusInjection F mul (inc j) a) →
        ∀ j v, restrictPoints (H j) (fieldPointArrow K F) ((κ₀ j).symm (Additive.ofMul v)).val =
          ((κ j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom v))).val := by
  obtain ⟨κ₀,h₀,ht⟩ := chainRootKernelGround mul inc f zero ex
  choose e he using fun j => chainGroundKer (f j)
  have hs (j : PairIndex I) (a : Additive Kˣ) :
      restrictPoints (H j) (fieldPointArrow K K) (((e j).trans (κ₀ j)).symm a).val =
        ((κ₀ j).symm a).val := by
    rw [← he]
    change (e j ((e j).symm _)).val = _
    rw [AddEquiv.apply_symm_apply]
  refine ⟨fun j => (e j).trans (κ₀ j),fun j a => (hs j a).trans (h₀ j a),?_⟩
  intro F _ _ κ hk j v
  rw [← chainGroundRestrict F,hs]
  exact ht F κ hk j v

#print axioms chainRootKernelRestrict
end Q484.JointCrystal
