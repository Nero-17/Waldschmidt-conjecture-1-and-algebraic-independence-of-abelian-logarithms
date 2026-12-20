import Q484.JointCrystal.CurveFieldBounded
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Height Q484.Geometry Q484.Readout Q484.Crystal Q484.Upper WeierstrassCurve.Affine

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [IsAlgClosed L] [CharZero K] [CharZero L] [DecidableEq L] [Algebra L ℂ]
  [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
  (W W₀ : WeierstrassCurve.Affine K) (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [GrpObj B₀] [IsCommMonObj B₀] [LocallyOfFiniteType B₀.hom]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "El" => Point (W.baseChange L)


theorem curve_field_unique (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M M' : IntermediateField K L) (Q : fieldRows G M) (Q' : fieldRows G M')
    (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (hQ' : N • Q' = restrictPoints G (fieldPointArrow K M') R)
    (fixing : M.fixingSubgroup = divStabilizer K L N (towerPoints K M L G Q) ⊓
          divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L))
    (fixing' : M'.fixingSubgroup = divStabilizer K L N (towerPoints K M' L G Q') ⊓
          divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L)) :
    M = M' := by
  have mul (D : IntermediateField K L) (x : fieldRows G D)
      (hx : N • x = restrictPoints G (fieldPointArrow K D) R) :
      N • towerPoints K D L G x = restrictPoints G (fieldPointArrow K L) R := by
    rw [← map_nsmul,hx]
    have h : towerArrow K D L ≫ fieldPointArrow K D = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K D L)
    change Additive.ofMul (towerArrow K D L ≫ fieldPointArrow K D ≫ R.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc,h]
  have eq := (mul M Q hQ).trans (mul M' Q' hQ').symm
  have sub : divStabilizer K L N (towerPoints K M L G Q) =
      divStabilizer K L N (towerPoints K M' L G Q') := by
    ext σ
    exact ⟨fun h => mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp h).1,
        divStabilizer_fiber h eq.symm,(mem_divStabilizer.mp h).2.2⟩,
      fun h => mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp h).1,
        divStabilizer_fiber h eq,(mem_divStabilizer.mp h).2.2⟩⟩
  have hh : M.fixingSubgroup = M'.fixingSubgroup := by rw [fixing,fixing',sub]
  exact (InfiniteGalois.fixedField_fixingSubgroup M).symm.trans
    ((congrArg IntermediateField.fixedField hh).trans (InfiniteGalois.fixedField_fixingSubgroup M'))

include d₀ d₁ in
set_option maxHeartbeats 1800000 in
theorem curve_field_degree_fixed (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : fieldRows B₀ L ≃+ Point (W₀.baseChange L))
    (b₁ : fieldRows B L ≃+ El)
    (M : IntermediateField K L) (Q : fieldRows G M)
    (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (fixing : M.fixingSubgroup = divStabilizer K L N (towerPoints K M L G Q) ⊓
          divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L)) :
    Module.finrank K M ≤ N ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7) := by
  obtain ⟨M',_,_,bound,Q',hQ',_,_,_,fixing'⟩ :=
    curve_field_bounded W W₀ d₀ d₁ G B B₀ N R i π hi hπ hex div b₀ b₁
  rw [curve_field_unique G B B₀ N R M M' Q Q' hQ hQ' fixing fixing']
  exact bound
#print axioms curve_field_unique
#print axioms curve_field_degree_fixed
end Q484.JointCrystal
