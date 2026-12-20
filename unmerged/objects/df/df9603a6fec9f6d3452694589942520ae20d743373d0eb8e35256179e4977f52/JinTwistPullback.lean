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
theorem jinTwistSource [GrpObj B] {T : Over (Spec (.of K))}
    (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (p : H ⟶ ambientBase B L) (n : B ⟶ B) [IsMonHom n]
    (sq : IsPullback u v p ((F).map n)) (δ : jinTwistBase σ H ≅ V)
    (p' : V ⟶ ambientBase B L) (hδ : δ.hom ≫ p' = jinTwistArrow σ p)
    (sec : curveHasSections p')
    (inc : ambientBase T L ⟶ X) (a : ambientBase T L ⟶ H)
    (hu : inc ≫ u = a) (hv : inc ≫ v = 1)
    (a' : ambientBase T L ⟶ V)
    (ha : (jinTwistSection σ T ≫ (G).map a) ≫ δ.hom = a')
    (ker : ∀ U (z : U ⟶ V), z ≫ p' = 1 → ∃ w, w ≫ a' = z) :
    EffectiveEpi (jinTwistArrow σ v).left ∧
    ∀ U (z : U ⟶ jinTwistBase σ X), z ≫ jinTwistArrow σ v = 1 →
      ∃ w, w ≫ (jinTwistSection σ T ≫ (G).map inc) = z := by
  have pb := jinTwistPullback σ u v p n sq δ p' hδ
  obtain ⟨h₁,h₂⟩ := jinTwistKernelLift σ inc a u v hu hv δ.hom a' ha
  refine ⟨curveLocalSectionEpi _ (sec.pullback pb),?_⟩
  intro U z hz
  obtain ⟨w,hw⟩ := ker U (z ≫ (G).map u ≫ δ.hom) (by
    rw [Category.assoc,pb.w,← Category.assoc,hz,MonObj.one_comp])
  refine ⟨w,pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc,h₁,hw]
  · rw [Category.assoc,h₂,MonObj.comp_one,hz]
#print axioms jinTwistSource
#print axioms jinTwistPullback
end
end Q484.JointCrystal
