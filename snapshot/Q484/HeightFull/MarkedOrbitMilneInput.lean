import Q484.HeightFull.MarkedOrbitMilneLift
import Q484.HeightComplex.FactorModeColumns
import Q484.HeightFull.MarkedUnitOrbitNatural
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal Q484.Height.MarkedProjection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  [Fintype I] [LinearOrder I] {C : AbelianVariety K}
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K}
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

open Q484.Height.ComplexFactor

theorem markedOrbitMilneInput {A : Type} [AddCommGroup A] (law : CurveFieldTorusLaw K)
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (π : ∀ j, T j ⟶ C.variety) [∀ j, IsMonHom (π j)]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (u : G ⟶ (∏ᶜ fun _ : I => C.variety)) (v : G ⟶ (∏ᶜ T))
    (sq : IsPullback u v (fibreBaseArrow I C.variety) (fibreTupleArrow π))
    [∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => C.variety) i)] [∀ j, IsMonHom (v ≫ Pi.π T j)]
    (φ₀ : C.points →+ A) (sur : Function.Surjective φ₀)
    (points : I → A) (ind : LinearIndependent ℤ points)
    (P : ∀ i, upperMarks i → C.points) (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (m : ∀ j, ActionMilneModel (C:=C) (π j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P j.val.1 ⟨j.val.2,j.property⟩)))
    (s D : PairIndex I → Kˣ) :
    ∃ (R : schemePoints G O) (coord : ∀ j, fieldRows (T j) L → L),
      (∀ i, mapFieldPoints (u ≫ Pi.π (fun _ : I => C.variety) i)
        (restrictPoints G (fieldPointArrow K L) R) = C.extend L (Function.surjInv sur (points i))) ∧
      (∀ j x (t : Lˣ), coord j (x + Additive.ofMul (unitPoint K L Unit
        (fun _ => Additive.ofMul t) ≫ (m j).inc)) = coord j x * (t : L)) ∧
      (∀ j, coord j (mapFieldPoints (v ≫ Pi.π T j) (restrictPoints G (fieldPointArrow K L) R)) =
        algebraMap K L (s j : K) * algebraMap K L (D j : K)) ∧
      ∀ j (w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C (m j).Uₐ),
        w ≫ vectorOpenMap C (m j).Uₐ = fieldPointArrow K L ≫ (Function.surjInv sur (points j.val.1)).toMul →
        coord j (Additive.ofMul (w ≫ actionMilneSection (m j))) = algebraMap K L (s j : K) := by
  have hb (i : I) : Function.surjInv sur (points i) ≠ 0 := by
    intro h
    exact ind.ne_zero i ((Function.surjInv_eq sur _).symm.trans ((congrArg φ₀ h).trans (map_zero φ₀)))
  have hne (j : PairIndex I) :
      Function.surjInv sur (points j.val.1) ≠ -P j.val.1 ⟨j.val.2,j.property⟩ := by
    intro h
    have he := congrArg φ₀ h
    rw [Function.surjInv_eq sur (points j.val.1),map_neg,labels] at he
    have hz : points j.val.1 + points j.val.2 = 0 := eq_neg_iff_add_eq_zero.mp he
    have hv : Finsupp.single j.val.1 (1 : ℤ) + Finsupp.single j.val.2 1 = 0 := by
      apply ind
      rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
        one_smul,one_smul,hz,map_zero]
    have hd := congrArg (fun w : I →₀ ℤ => w j.val.1) hv
    by_cases hji : j.val.2 = j.val.1 <;> simp [Finsupp.single_apply,hji] at hd
  exact markedOrbitMilneLift law π u v sq (fun j => P j.val.1 ⟨j.val.2,j.property⟩)
    (fun i => Function.surjInv sur (points i)) hb hne m s D

theorem markedOrbitMilneProj {A E : Type} [AddCommGroup A]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (u : G ⟶ (∏ᶜ fun _ : I => C.variety))
    [∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => C.variety) i)]
    (φ₀ : C.points →+ A) (sur : Function.Surjective φ₀) (points : I → A)
    (identify : C.pointsOver L → E) (base : A → E)
    (compat : ∀ x, identify (C.extend L x) = base (φ₀ x))
    (R : schemePoints G O)
    (proj : ∀ i, mapFieldPoints (u ≫ Pi.π (fun _ : I => C.variety) i)
        (restrictPoints G (fieldPointArrow K L) R) = C.extend L (Function.surjInv sur (points i))) :
    (fun i => identify (mapFieldPoints (u ≫ Pi.π (fun _ : I => C.variety) i)
        (restrictPoints G (fieldPointArrow K L) R))) = fun i => base (points i) := by
  funext i
  rw [proj,compat,Function.surjInv_eq sur (points i)]

#print axioms markedOrbitMilneInput
#print axioms markedOrbitMilneProj
end Q484.HeightFull
