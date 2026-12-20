import Q484.JointCrystal.JinTwistGroup
import Q484.JointCrystal.Entry75JinBaerLift
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {X H : Over (Spec (.of L))} {T Y B : Over (Spec (.of K))}
local notation "F" => Over.pullback (fieldSpecMap K L)
local notation "G" => Over.pullback (jinSigma σ)

theorem jinTwistBind [GrpObj B] (inc : ambientBase T L ⟶ X)
    (a : ambientBase T L ⟶ H) (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (hu : inc ≫ u = a) (hv : inc ≫ v = 1) :
    (jinTwistSection σ T ≫ (G).map inc) ≫ (G).map u =
      jinTwistSection σ T ≫ (G).map a ∧
    (jinTwistSection σ T ≫ (G).map inc) ≫ jinTwistArrow σ v = 1 := by
  constructor
  · rw [Category.assoc,← Functor.map_comp,hu]
  · have he : jinTwistArrow σ (inc ≫ v) = 1 := by
      have e := jinTwistPre σ (inc ≫ v) (𝟙 (ambientBase B L))
      rw [Category.comp_id] at e
      rw [← e,hv]
      haveI := jinTwistHom σ (𝟙 (ambientBase B L))
      rw [Functor.map_one,MonObj.one_comp]
    rw [Category.assoc,jinTwistPre,he,MonObj.comp_one]

theorem jinTwistSecond {U V Z W A S : Over (Spec (.of L))}
    [GrpObj U] [GrpObj V] [GrpObj Z] [GrpObj W] [GrpObj A] [GrpObj S]
    (p : V ⟶ A) (n : A ⟶ A) (u : U ⟶ V) (v : U ⟶ A)
    [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p n)
    (c : Z ⟶ V) (b : Z ⟶ A) [IsMonHom c] [IsMonHom b] (e : c ≫ p = b ≫ n)
    (inc : S ⟶ Z) (a : S ⟶ V) (hc : inc ≫ c = a) (hb : inc ≫ b = 1)
    (i : S ⟶ U) (hi : i ≫ u = a) (hi' : i ≫ v = 1)
    (r : W ⟶ A) (j : S ⟶ W)
    (φ : U ⟶ W) [IsMonHom φ] (hφ : i ≫ φ = j) (hr : φ ≫ r = v) :
    let g := sq.lift c b e ≫ φ
    IsMonHom g ∧ inc ≫ g = j ∧ g ≫ r = b ∧
      ∀ (x : fieldSource L ⟶ Z),
        x ≫ g = sq.lift (x ≫ c) (x ≫ b) (by rw [Category.assoc,e,Category.assoc]) ≫ φ := by
  letI := entry75JinLiftHom sq c b e
  have h : inc ≫ sq.lift c b e = i := by
    apply sq.hom_ext
    · rw [Category.assoc,sq.lift_fst,hc,hi]
    · rw [Category.assoc,sq.lift_snd,hb,hi']
  refine ⟨inferInstance,by rw [← Category.assoc,h,hφ],by rw [Category.assoc,hr,sq.lift_snd],?_⟩
  intro x
  rw [← Category.assoc]
  apply congrArg (fun t => t ≫ φ)
  apply sq.hom_ext
  · rw [Category.assoc,sq.lift_fst,sq.lift_fst]
  · rw [Category.assoc,sq.lift_snd,sq.lift_snd]
#print axioms jinTwistBind
#print axioms jinTwistSecond
end
end Q484.JointCrystal
