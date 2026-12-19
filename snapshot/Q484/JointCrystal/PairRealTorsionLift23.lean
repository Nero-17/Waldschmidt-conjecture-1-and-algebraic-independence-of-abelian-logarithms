import Q484.JointCrystal.ManyPairActualBasis

namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open Q484.CrystalFull Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open scoped CategoryTheory.MonObj
open Q484.HeightFull Q484.AddSection Q484.AddGraph
attribute [local instance] sectionAlgebra weierstrassAction primeFact
set_option maxHeartbeats 2400000

theorem pairRealTorsionLift23 {S K Ω : Type} [Fintype S] [DecidableEq S]
    [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois K Ω]
    {W : Option S → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (W i) Ω)
    (N : ℕ) [NeZero N] (F : IntermediateField K Ω) [DecidableEq F]
    (M : Option S → ManyNodeVectorModel K)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i)) :
    ∃ q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F),
      ∀ i p, φ i (q i p).val = p.val := by
  classical
  suffices h : ∀ i (p : killedBy N ((W i).baseChange F).Point),
      ∃ x : killedBy N ((M i).A.pointsOver F), φ i x.val = p.val from
    ⟨fun i p => (h i p).choose, fun i p => (h i p).choose_spec⟩
  intro i p
  let j := Point.map (W' := W i) (IsScalarTower.toAlgHom K F Ω)
  have hj : Function.Injective j :=
    Point.map_injective (W' := W i) (IsScalarTower.toAlgHom K F Ω)
  let b := (betti i).basis N (NeZero.ne N)
  let f : ZMod N × ZMod N → ZMod N × ZMod N :=
    fun x => b (torsionProjection N j (torsionProjection N (φ i) ((β i).symm x)))
  have hf : Function.Injective f := by
    intro x y h
    apply (β i).symm.injective
    apply Subtype.ext
    apply inj i
    apply hj
    exact congrArg Subtype.val (b.injective h)
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hf) (b (torsionProjection N j p))
  exact ⟨(β i).symm x, hj (congrArg Subtype.val (b.injective hx))⟩

#print axioms pairRealTorsionLift23
end Q484.JointCrystal
