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
theorem jinTwistPoint_map (u : X ⟶ H) (x : fieldSource L ⟶ X) :
    jinTwistPoint σ x ≫ (G).map u = jinTwistPoint σ (x ≫ u) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (f := H.hom) (g := jinSigma σ)
  · have h : ((G).map u).left ≫ pullback.fst H.hom (jinSigma σ) =
        pullback.fst X.hom (jinSigma σ) ≫ u.left := pullback.lift_fst _ _ _
    rw [Over.comp_left,Category.assoc,h]
    unfold jinTwistPoint
    simp only [Over.homMk_left, pullback.lift_fst_assoc, pullback.lift_fst, Over.comp_left,
      Category.assoc,jinSigma]
  · exact (Over.w _).trans (Over.w _).symm

theorem jinTwistSecondPoint {V U : Over (Spec (.of L))}
    (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (δ : jinTwistBase σ H ⟶ V) (p : V ⟶ ambientBase B L)
    (n : ambientBase B L ⟶ ambientBase B L)
    (u' : U ⟶ V) (v' : U ⟶ ambientBase B L) (sq : IsPullback u' v' p n)
    (e : ((G).map u ≫ δ) ≫ p = jinTwistArrow σ v ≫ n)
    (x : fieldSource L ⟶ X) :
    let z := jinTwistPoint σ x ≫ sq.lift ((G).map u ≫ δ) (jinTwistArrow σ v) e
    z ≫ u' = jinTwistPoint σ (x ≫ u) ≫ δ ∧
      ambientForgetPoint (z ≫ v') = galoisArrow σ ≫ ambientForgetPoint (x ≫ v) := by
  intro z
  unfold z
  constructor
  · rw [Category.assoc,sq.lift_fst,← Category.assoc,jinTwistPoint_map]
  · rw [Category.assoc,sq.lift_snd,jinTwistRead]

theorem jinTwistSquare {V : Over (Spec (.of L))}
    (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (p : H ⟶ ambientBase B L) (n : B ⟶ B)
    (sq : IsPullback u v p ((F).map n))
    (δ : jinTwistBase σ H ⟶ V) (p' : V ⟶ ambientBase B L)
    (hδ : δ ≫ p' = jinTwistArrow σ p) :
    ((G).map u ≫ δ) ≫ p' = jinTwistArrow σ v ≫ (F).map n := by
  rw [Category.assoc,hδ,jinTwistPre,jinTwistPost,sq.w]

theorem jinTwistKernelLift {V : Over (Spec (.of L))} [GrpObj B]
    (inc : ambientBase T L ⟶ X) (a : ambientBase T L ⟶ H)
    (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (hu : inc ≫ u = a) (hv : inc ≫ v = 1)
    (δ : jinTwistBase σ H ⟶ V) (a' : ambientBase T L ⟶ V)
    (hδ : (jinTwistSection σ T ≫ (G).map a) ≫ δ = a') :
    (jinTwistSection σ T ≫ (G).map inc) ≫ ((G).map u ≫ δ) = a' ∧
    (jinTwistSection σ T ≫ (G).map inc) ≫ jinTwistArrow σ v = 1 := by
  obtain ⟨h₁,h₂⟩ := jinTwistBind σ inc a u v hu hv
  exact ⟨by rw [← Category.assoc,h₁,hδ],h₂⟩
#print axioms jinTwistSquare
#print axioms jinTwistKernelLift
#print axioms jinTwistSecondPoint
#print axioms jinTwistBind
#print axioms jinTwistSecond
end
end Q484.JointCrystal
