import Q484.JointCrystal.JinTwistSecond
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {X H V : Over (Spec (.of L))} {B : Over (Spec (.of K))}
local notation "F" => Over.pullback (fieldSpecMap K L)
local notation "G" => Over.pullback (jinSigma σ)

def jinTwistBaseIso (B : Over (Spec (.of K))) :
    jinTwistBase σ (ambientBase B L) ≅ ambientBase B L where
  hom := jinTwistArrow σ (𝟙 (ambientBase B L))
  inv := jinTwistSection σ B
  inv_hom_id := jinTwistSection_right σ B
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext (f := (ambientBase B L).hom) (g := jinSigma σ)
    · apply pullback.hom_ext (f := B.hom) (g := fieldSpecMap K L)
      · simp only [Over.comp_left, Over.id_left, Category.assoc, jinTwistSection,
          jinTwistArrow,Over.homMk_left,pullback.lift_fst_assoc,pullback.lift_fst,
          Category.id_comp,jinSigma]
      · change _ ≫ pullback.fst _ _ ≫ (ambientBase B L).hom = _ ≫ _ ≫ (ambientBase B L).hom
        rw [pullback.condition,← Category.assoc,← Category.assoc]
        exact congrArg (fun f => f ≫ jinSigma σ) ((Over.w _).trans (Over.w _).symm)
    · exact (Over.w _).trans (Over.w _).symm

theorem jinTwistPullback (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (p : H ⟶ ambientBase B L) (n : B ⟶ B)
    (sq : IsPullback u v p ((F).map n)) (δ : jinTwistBase σ H ≅ V)
    (p' : V ⟶ ambientBase B L) (hδ : δ.hom ≫ p' = jinTwistArrow σ p) :
    IsPullback ((G).map u ≫ δ.hom) (jinTwistArrow σ v) p' ((F).map n) := by
  refine ((G).map_isPullback sq).of_iso (Iso.refl _) δ (jinTwistBaseIso σ B)
    (jinTwistBaseIso σ B) (Category.id_comp _).symm ?_ ?_ ?_
  · change (G).map v ≫ jinTwistArrow σ (𝟙 (ambientBase B L)) = 𝟙 _ ≫ _
    rw [jinTwistPre,Category.comp_id,Category.id_comp]
  · change (G).map p ≫ jinTwistArrow σ (𝟙 (ambientBase B L)) = δ.hom ≫ p'
    rw [jinTwistPre,Category.comp_id,hδ]
  · exact (jinTwistDescent σ).naturality n
#print axioms jinTwistPullback
end
end Q484.JointCrystal
