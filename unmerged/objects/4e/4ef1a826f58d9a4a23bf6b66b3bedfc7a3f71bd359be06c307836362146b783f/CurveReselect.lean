import Q484.SingleCrystal.CurveFieldUnique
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



theorem curve_reselect (N : ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : IntermediateField K L) (Q : fieldRows G M)
    (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (fixing : M.fixingSubgroup = divStabilizer K L N (towerPoints K M L G Q) ⊓
          divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L))
    (X : fieldRows G L) (hX : N • X = restrictPoints G (fieldPointArrow K L) R) :
    ∃ Y : fieldRows G M, N • Y = restrictPoints G (fieldPointArrow K M) R ∧
      towerPoints K M L G Y = X ∧
      M.fixingSubgroup = divStabilizer K L N (towerPoints K M L G Y) ⊓
        divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L) := by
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

  have eq := (mul M Q hQ).trans hX.symm
  have sub : divStabilizer K L N (towerPoints K M L G Q) = divStabilizer K L N X := by
    ext σ
    exact ⟨fun h => mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp h).1,
        divStabilizer_fiber h eq.symm,(mem_divStabilizer.mp h).2.2⟩,
      fun h => mem_divStabilizer.mpr ⟨(mem_divStabilizer.mp h).1,
        divStabilizer_fiber h eq,(mem_divStabilizer.mp h).2.2⟩⟩
  rw [sub] at fixing
  have desc : ∃ Y : fieldRows G M, towerPoints K M L G Y = X := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    apply descendFixed G M.fixingSubgroup X
    intro σ hσ
    rw [fixing] at hσ
    exact (mem_divStabilizer.mp hσ.1.1).2.1
  obtain ⟨Y,hY⟩ := desc
  refine ⟨Y,?_,hY,by rw [hY]; exact fixing⟩
  apply towerPoints_injective K M L G
  rw [map_nsmul,hY,← hQ,map_nsmul,eq]

theorem curve_reselect_sequence (N : ℕ → ℕ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → IntermediateField K L) (Q : ∀ t, fieldRows G (M t))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (fixing : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
          divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L))
    (X : ℕ → fieldRows G L) (hX : ∀ t, N t • X t = restrictPoints G (fieldPointArrow K L) R) :
    ∃ Y : ∀ t, fieldRows G (M t), (∀ t, N t • Y t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
      (∀ t, towerPoints K (M t) L G (Y t) = X t) ∧
      (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Y t)) ⊓
        divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) := by
  choose Y hY he hf using fun t => curve_reselect G B B₀ (N t) R (M t) (Q t) (hQ t) (fixing t) (X t) (hX t)
  exact ⟨Y,hY,he,hf⟩
#print axioms curve_reselect
#print axioms curve_reselect_sequence
end Q484.JointCrystal
