import Q484.JointCrystal.JinReadTwist
import Q484.JointCrystal.JinTwistPicLift
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Curve
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {Y T : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj T] [IsCommMonObj T]
    [IsAffine (ambientBase T L).left]
local notation "Pts" => Over.mk (fieldSpecMap K L)
local notation "F" => Over.pullback (fieldSpecMap K L)
variable (A : AbelianVariety K) (N : ℕ)
local notation "n" => (F).map (A.multiplication (N : ℤ))
local notation "Z" => ambientBase A.variety L
theorem jinReadPic
    (r : Y ⟶ A.variety) [IsMonHom r] (j : T ⟶ Y) [IsMonHom j]
    [Mono ((F).map j)]
    (dst : ∀ W (z : W ⟶ ambientBase Y L), z ≫ (F).map r = 1 → ∃ w, w ≫ (F).map j = z)
    (Γ : Subgroup (L ≃ₐ[K] L)) (P : A.pointsOver L) (base : ∀ sigma : Γ, sigma • P = P)
    (H : PullIndex N P → JinExtensionFrame (ambientBase T L) Z)
    [∀ b, IsMonHom (H b).p]
    (extensions : Set (Quotient (jinExtensionSetoid (ambientBase T L) Z)))
    (pic : Quotient (jinExtensionSetoid (ambientBase T L) Z) → A.pointsOver L)
    (valid : ∀ b, jinExtensionClass (H b) ∈ extensions)
    (stable : ∀ sigma : Γ, ∀ b, jinExtensionClass (jinTwistedFrame sigma.val (H b)) ∈ extensions)
    (faithful : Set.InjOn pic extensions)
    (natural : ∀ sigma : Γ, ∀ b, pic (jinExtensionClass (jinTwistedFrame sigma.val (H b))) =
      sigma • pic (jinExtensionClass (H b)))
    (label : ∀ b, pic (jinExtensionClass (H b)) = b.val)
    (X : PullIndex N P → Over (Spec (.of L))) [∀ b, GrpObj (X b)] [∀ b, IsCommMonObj (X b)]
    (u : ∀ b, X b ⟶ (H b).total) (v : ∀ b, X b ⟶ Z)
    [∀ b, IsMonHom (u b)] [∀ b, IsMonHom (v b)]
    (sq : ∀ b, IsPullback (u b) (v b) (H b).p n)
    (i : ∀ b, ambientBase T L ⟶ X b)
    (hi : ∀ b, i b ≫ u b = (H b).i) (hj : ∀ b, i b ≫ v b = 1)
    (hp : ∀ b, curveHasSections (H b).p)
    (ka : ∀ b W (z : W ⟶ (H b).total), z ≫ (H b).p = 1 → ∃ w, w ≫ (H b).i = z)
    (φ : ∀ b, X b ≅ ambientBase Y L) [∀ b, IsMonHom (φ b).hom]
    (hφ : ∀ b, i b ≫ (φ b).hom = (F).map j) (bφ : ∀ b, (φ b).hom ≫ (F).map r = v b)
    (q : PullIndex N P) :
    let π := fun b => jinReadProjection (H b).p
    let read := fun b => jinReadComparison N (H b).p n (u b) (v b) (sq b) (jinReadMultiply A N) (φ b)
    (∀ b x, mapFieldPoints r (read b x) = nPullbackPr N (π b) x) ∧
    ∀ sigma : Γ, let b := pullIndexTranslate N P base sigma q
    ∃ lift : schemePoints (H q).total (fieldSource L) →+ schemePoints (H b).total (fieldSource L),
    ∃ comm : ∀ h, sigma • π q h = π b (lift h),
    ∃ C : CurveTwistDiagram L (schemePoints Y Pts), ∀ x,
      C.Evaluates (sigma • read q x) (read b (nPullbackMap N (π q) (π b) (pullBaseMap sigma) lift comm x)) := by
  intro π read
  refine ⟨fun b => jinReadComparisonOver N _ n _ _ (sq b) (jinReadMultiply A N) (φ b) r (bφ b),?_⟩
  intro sigma b
  obtain ⟨δ,hδ,_,ki,qp⟩ := jinTwistPic sigma.val (H q) (H b) pic (natural sigma q) extensions
    (stable sigma q) (valid b) faithful q.val (label q) (label b)
  letI := hδ
  have comm := jinTwistCommutes sigma.val (π q) (π b) (jinTwistLift sigma.val δ.hom)
    δ.hom (H q).p (H b).p ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
    ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩ (fun _ => rfl) (fun _ => rfl) qp (fun _ => rfl)
  refine ⟨jinTwistLift sigma.val δ.hom,comm,?_⟩
  exact jinReadTwist sigma.val A N r j dst (H q).p (H b).p (u q) (v q) (sq q) (u b) (v b) (sq b)
    (i q) (H q).i (hi q) (hj q) (i b) (H b).i (hi b) (hj b) (hp b) (ka b)
    (φ q) (φ b) (hφ q) (hφ b) (bφ q) (bφ b) δ ki qp comm
#print axioms jinReadPic
end
end Q484.JointCrystal
