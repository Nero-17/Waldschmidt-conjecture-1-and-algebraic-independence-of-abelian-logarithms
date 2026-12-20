import Q484.HeightFull.MarkedUnitMapUnique
import Q484.Geometry.Galois

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
noncomputable section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {G B T : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G]
  [GrpObj B] [IsCommMonObj B] [GrpObj T] [IsCommMonObj T]
local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "tgt" => Over.mk (fieldSpecMap K F)

def markedGroundMap (f : G ⟶ B) [IsMonHom f] :
    schemePoints G src →+ schemePoints B src where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := src) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

theorem markedOrbitNatural (F : Type) [Field F] [Algebra K F]
    (f : G ⟶ B) [IsMonHom f] (x : schemePoints G src) :
    restrictPoints B (fieldPointArrow K F) (markedGroundMap f x) =
      mapFieldPoints f (restrictPoints G (fieldPointArrow K F) x) :=
  congrArg Additive.ofMul (Category.assoc (fieldPointArrow K F) x.toMul f).symm

theorem markedOrbitLiftNatural (F : Type) [Field F] [Algebra K F]
    (p : schemePoints G src) (lift : G ⟶ T) [IsMonHom lift]
    (pr : T ⟶ B) [IsMonHom pr] :
    restrictPoints T (fieldPointArrow K F) (markedGroundMap lift p) =
      mapFieldPoints lift (restrictPoints G (fieldPointArrow K F) p) ∧
    ∀ x, restrictPoints B (fieldPointArrow K F) (markedGroundMap pr x) =
      mapFieldPoints pr (restrictPoints T (fieldPointArrow K F) x) :=
  ⟨markedOrbitNatural F lift p, markedOrbitNatural F pr⟩

theorem markedOrbitMapNatural [CharZero F] {g₂ g₃ : K}
    (φ₀ : schemePoints B src →+ (markedShort g₂ g₃).Point)
    (φ : schemePoints B tgt →+ (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).Point)
    (i₀ : Function.Injective φ₀) (iF : Function.Injective φ)
    (hx : ∀ a, markedX (φ (restrictPoints B (fieldPointArrow K F) a)) =
      algebraMap K F (markedX (φ₀ a)))
    (hy : ∀ a, markedY (φ (restrictPoints B (fieldPointArrow K F) a)) =
      algebraMap K F (markedY (φ₀ a))) (a : schemePoints B src) :
    φ (restrictPoints B (fieldPointArrow K F) a) = markedMapPoint (algebraMap K F) g₂ g₃ (φ₀ a) := by
  refine markedMapPoint_unique (algebraMap K F) φ₀
    (φ.comp (restrictPoints B (fieldPointArrow K F))) ?_ hx hy a
  intro x
  simp only [AddMonoidHom.comp_apply, map_eq_zero_iff _ iF,
    map_eq_zero_iff _ (fieldPoints_injective K F B), map_eq_zero_iff _ i₀]

#print axioms markedOrbitLiftNatural
#print axioms markedOrbitMapNatural
end
end Q484.HeightFull

