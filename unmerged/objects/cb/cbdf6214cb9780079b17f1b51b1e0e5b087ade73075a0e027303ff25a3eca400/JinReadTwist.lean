import Q484.JointCrystal.JinReadComparison
import Q484.JointCrystal.JinTwistLift
import Q484.JointCrystal.JinTwistPullback
import Q484.Curve.ModelBaseObject
import Q484.JointCrystal.JinMultiplyBase
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Curve
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false
set_option maxRecDepth 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {X H U V : Over (Spec (.of L))} {Y T : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [GrpObj H] [IsCommMonObj H]
    [GrpObj U] [IsCommMonObj U] [GrpObj V] [IsCommMonObj V]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj T] [IsCommMonObj T]
    [IsAffine (ambientBase T L).left]
local notation "Pts" => Over.mk (fieldSpecMap K L)
local notation "F" => Over.pullback (fieldSpecMap K L)
attribute [local instance] curve_multiply_hom
variable (σ : L ≃ₐ[K] L) (A : AbelianVariety K) (N : ℕ)
local notation "G" => Over.pullback (jinSigma σ)
local notation "n" => (F).map (A.multiplication (N : ℤ))
local notation "Z" => ambientBase A.variety L
theorem jinReadTwist
    (r : Y ⟶ A.variety) [IsMonHom r] (j : T ⟶ Y) [IsMonHom j]
    [Mono ((F).map j)]
    (dst : ∀ W (z : W ⟶ ambientBase Y L), z ≫ (F).map r = 1 → ∃ w, w ≫ (F).map j = z)
    (p : H ⟶ Z) [IsMonHom p] (p' : V ⟶ Z) [IsMonHom p']
    (u : X ⟶ H) (v : X ⟶ Z) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p n)
    (u' : U ⟶ V) (v' : U ⟶ Z) [IsMonHom u'] [IsMonHom v'] (sq' : IsPullback u' v' p' n)
    (i : ambientBase T L ⟶ X) (a : ambientBase T L ⟶ H) (hi : i ≫ u = a) (hj : i ≫ v = 1)
    (i' : ambientBase T L ⟶ U) (a' : ambientBase T L ⟶ V) (hi' : i' ≫ u' = a') (hj' : i' ≫ v' = 1)
    (hp : curveHasSections p') (ka : ∀ W (z : W ⟶ V), z ≫ p' = 1 → ∃ w, w ≫ a' = z)
    (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom] (ψ : U ≅ ambientBase Y L) [IsMonHom ψ.hom]
    (hφ : i ≫ φ.hom = (F).map j) (hψ : i' ≫ ψ.hom = (F).map j)
    (bφ : φ.hom ≫ (F).map r = v) (bψ : ψ.hom ≫ (F).map r = v')
    (δ : jinTwistBase σ H ≅ V) [IsMonHom δ.hom]
    (hδ : (jinTwistSection σ T ≫ (G).map a) ≫ δ.hom = a')
    (hpδ : δ.hom ≫ p' = jinTwistArrow σ p)
    (comm : ∀ h, σ • jinReadProjection p h = jinReadProjection p' (jinTwistLift σ δ.hom h)) :
    ∃ C : CurveTwistDiagram L (schemePoints Y Pts), ∀ x,
      C.Evaluates (σ • jinReadComparison N p n u v sq (jinReadMultiply A N) φ x)
        (jinReadComparison N p' n u' v' sq' (jinReadMultiply A N) ψ
          (nPullbackMap N (jinReadProjection p) (jinReadProjection p') (pullBaseMap σ)
            (jinTwistLift σ δ.hom) comm x)) := by
  letI : IsMonHom n := by
    rw [← jinMultiplyBase A L N]
    exact curve_multiply_hom _ _
  have st := jinTwistPullback σ u v p (A.multiplication (N : ℤ)) sq δ p' hpδ
  letI := jinTwistHom σ v
  letI := jinTwistHom σ φ.hom
  obtain ⟨hu,hv⟩ := jinTwistKernelLift σ i a u v hi hj δ.hom a' hδ
  have e := jinTwistSquare σ u v p (A.multiplication (N : ℤ)) sq δ.hom p' hpδ
  let g := sq'.lift ((G).map u ≫ δ.hom) (jinTwistArrow σ v) e ≫ ψ.hom
  obtain ⟨hg,kernel,quot,_⟩ := jinTwistSecond p' n u' v' sq' ((G).map u ≫ δ.hom)
    (jinTwistArrow σ v) e _ a' hu hv i' hi' hj' ((F).map r) ((F).map j) ψ.hom hψ bψ
  letI : IsMonHom g := hg
  letI : IsMonHom (show (modelBaseObject A L).variety ⟶ (modelBaseObject A L).variety from n) :=
    by rw [← jinMultiplyBase A L N]; exact curve_multiply_hom _ _
  letI : IsMonHom (show jinTwistBase σ X ⟶ (modelBaseObject A L).variety from jinTwistArrow σ v) :=
    jinTwistHom σ v
  letI : IsMonHom (show ambientBase Y L ⟶ (modelBaseObject A L).variety from (F).map r) :=
    inferInstanceAs (IsMonHom ((F).map r))
  refine ⟨curveTwistOfPullback (modelBaseObject A L) p' n _ _ st hp a' ka _ hu hv
    ((F).map j) ((F).map r) dst (jinTwistArrow σ φ.hom) g
    (jinTwistKernelActual σ i φ.hom j hφ) kernel (jinTwistQuotient σ φ.hom r v bφ) quot
    (jinTwistReadMap L Y),?_⟩
  intro x
  let c := jinPullRead N p n u v sq (jinReadMultiply A N)
  let c' := jinPullRead N p' n u' v' sq' (jinReadMultiply A N)
  obtain ⟨t,hf,hs⟩ := jinTwistBaseEvaluates σ φ.hom g (jinTwistReadMap L Y)
    (jinTwistReadMap_apply L Y) (c.symm x)
  have h := jinTwistCoordinates σ (jinReadProjection p) (jinReadProjection p')
    (jinTwistLift σ δ.hom) comm u v δ.hom p' n u' v' sq' e c c' Additive.ofMul Additive.ofMul
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) φ.hom ψ.hom x
  exact ⟨Additive.ofMul t,hf,hs.trans h.2⟩
#print axioms jinReadTwist
end
end Q484.JointCrystal
