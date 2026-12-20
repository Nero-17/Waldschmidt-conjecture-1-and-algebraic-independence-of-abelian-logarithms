import Q484.JointCrystal.JinReadPic
import Q484.JointCrystal.Entry75JinRigid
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
theorem jinReadRigid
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
    (q : PullIndex N P)
    (inc : Additive Lˣ →+ schemePoints Y Pts)
    (e : killedBy N (A.pointsOver L) →+ (killedBy N (A.pointsOver L) →+ killedBy N (Additive Lˣ)))
    (B : killedBy N (A.pointsOver L) → Type) [∀ t, AddCommGroup (B t)]
    (s : ∀ t, B t →+ A.pointsOver L) (κ : ∀ t, (s t).ker ≃+ Additive Lˣ)
    (sec : ∀ t, A.pointsOver L →+ B t) (hu : ∀ t x, s t (sec t x) = N • x)
    (g : killedBy N (A.pointsOver L) → A.pointsOver L → Lˣ)
    (rigid : ∀ t (a : killedBy N (A.pointsOver L)), (κ t ⟨sec t a.val,by
      change s t (sec t a.val) = 0
      rw [hu]; exact a.property⟩).toMul = g t 0 / g t a.val)
    (milne : ∀ t a, (e a t).val.toMul = g t 0 / g t a.val) :
    let π := fun b => jinReadProjection (H b).p
    let read := fun b => jinReadComparison N (H b).p n (u b) (v b) (sq b) (jinReadMultiply A N) (φ b)
    ∀ (add : ∀ (b : PullIndex N P) (t : killedBy N (A.pointsOver L)), b.val - q.val = t.val →
      baerFibre (π q) (s t) →+ schemePoints (H b).total (fieldSource L))
    (overSum : ∀ b t h z, π b (add b t h z) = π q z.val.1)
    (diagram : ∀ (b : PullIndex N P) (t : killedBy N (A.pointsOver L)), b.val - q.val = t.val →
      CurveBaerDiagram L (schemePoints Y Pts)),
    (∀ b t h (a : A.pointsOver L) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
      (diagram b t h).Evaluates (read b (baerPoint N (π b) a (add b t h z) (ha.trans (overSum b t h z).symm)))
        (read q (baerPoint N (π q) a z.val.1 ha))
          (inc (κ t ⟨z.val.2 - sec t a,by
            change s t (z.val.2 - sec t a) = 0
            rw [map_sub,hu,ha,z.property,sub_self]⟩))) →
    Nonempty (WindowRigidSection N P q base inc (mapFieldPoints r) (-e)) := by
  intro π read add overSum diagram coords
  obtain ⟨overBase,conj⟩ := jinReadPic A N r j dst Γ P base H extensions pic valid stable faithful
    natural label X u v sq i hi hj hp ka φ hφ bφ q
  choose lift comm twist eval using conj
  exact ⟨entry75JinRigid N P q base inc (mapFieldPoints r) e
    (fun b => schemePoints (H b).total (fieldSource L)) π read overBase lift comm twist eval
    B s κ sec hu g rigid milne add overSum diagram coords⟩
#print axioms jinReadRigid
end
end Q484.JointCrystal
