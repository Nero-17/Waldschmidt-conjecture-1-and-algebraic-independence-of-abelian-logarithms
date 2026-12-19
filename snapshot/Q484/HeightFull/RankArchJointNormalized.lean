import Q484.HeightFull.RankArchJointGiven
import Q484.HeightComplex.RankArchJointCorrection
import Q484.HeightComplex.RankArchJointShift
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option quotPrecheck false
variable {L I : Type} [Field L] [LinearOrder I] [Fintype I]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    {torus : PairIndex I → Over (Spec (.of L))} [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    {G₀ : Over (Spec (.of L))} [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
local instance jointNormalizedProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive


open Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
open Q484.Main Q484.Curve Q484.HeightComplex
include joint in
theorem rankArchJointNormalized
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {g₂ g₃ : L} (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    [NumberField L] [Algebra L ℂ] {c : L}
    (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, (markedTransport (markedComplexCurve (F:=L) g₂ g₃)) (u (data.projC (lg a))) =
      markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h,
      (markedTransport (markedComplexCurve (F:=L) g₂ g₃)) (u (data.projC z)) =
        .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ (markedTransport (markedComplexCurve (F:=L) g₂ g₃))
      (u (data.projC z)) = 0)
    (R₀ : schemePoints G₀ (fieldSource L))
    (hb : ∀ i, φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀) = points i) :
    let liftV := fun i => vE ≫ Pi.π (fun _ : I => E.total) i
    ∃ (a : I → A.points) (R : I → E.points) (Rstar : schemePoints G (fieldSource L)),
    let P := fun (i : I) (j : upperMarks i) => a j.val
    markedGroundMap r₀ Rstar = R₀ ∧
    (∀ i, φ₀ (a i) = points i) ∧
    (∀ i j, φ₀ (P i j) = points j.val) ∧
    (∀ i, markedGroundMap (liftV i) Rstar = R i) ∧
    (∀ i, φ₀ (markedGroundMap (liftV i ≫ E.projection) Rstar) = points i) ∧
    (∀ i, E.project _ (R i) = a i) ∧
    ∀ i, restrictPoints E.total (fieldPointArrow L ℂ) (R i) =
      data.expV (lg (points i),data.ζ (lg (points i)) - 1 /
        (-2 * data.X (lg (points i)) / data.Y (lg (points i)))) := by
  intro liftV
  obtain ⟨a,Rold,_,_,ha,_,_,_,hpr,logs⟩ :=
    rankArchJointGiven E u₀ r₀ vE joint e s hs φ₀ inj₀ sur points ind compat₀ data u rep lg law R₀ hb
  let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
    (u.toAddMonoidHom.comp data.projC)
  have nz (i : I) : data.projC (lg (points i)) ≠ 0 := by
    intro h
    have hp := law (points i)
    rw [h,map_zero,map_zero] at hp
    exact ind.ne_zero i ((map_eq_zero_iff _ (markedMapPoint_injective _ _ _)).mp hp.symm)
  choose R eqR evalR using fun i => rankArchJointShift data (lg (points i)) (Rold i) (logs i)
    (-(1 / (-2 * markedX (points i) / markedY (points i)))) (nz i)
  have hproj (i : I) : E.project _ (R i) = a i := (eqR i).trans (hpr i)
  let d := Pi.lift (fun i => (R i).toMul)
  have hw : R₀.toMul ≫ u₀ = d ≫ Pi.lift (fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection) := by
    apply Pi.hom_ext
    intro i
    have eq : markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀ = E.project _ (R i) := by
      apply inj₀
      rw [hb,hproj,ha]
    simp only [d,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π_assoc]
    exact congrArg Additive.toMul eq
  let Rstar : schemePoints G (fieldSource L) := Additive.ofMul (joint.lift R₀.toMul d hw)
  have hR : ∀ i, markedGroundMap (liftV i) Rstar = R i := by
    intro i
    apply Additive.toMul.injective
    change joint.lift R₀.toMul d hw ≫ vE ≫ Pi.π _ i = _
    rw [← Category.assoc,joint.lift_snd]
    exact Pi.lift_comp_π _ _
  refine ⟨a,R,Rstar,?_,ha,fun _ j => ha j.val,hR,?_,hproj,?_⟩
  · apply Additive.toMul.injective
    exact joint.lift_fst _ _ _
  · intro i
    have he : markedGroundMap (liftV i ≫ E.projection) Rstar =
        E.project _ (markedGroundMap (liftV i) Rstar) := by
      apply Additive.toMul.injective
      exact (Category.assoc Rstar.toMul (liftV i) E.projection).symm
    rw [he,hR,hproj,ha]
  intro i
  rw [evalR,rankArchJointCorrection points ind proj lg law affine zeros data.ζ i]
#print axioms rankArchJointNormalized
end Q484.Height
