import Q484.JointCrystal.JinReadPic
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

attribute [local instance] curve_multiply_hom

def jinGroundFrame (r : Y ⟶ A.variety) (j : T ⟶ Y) :
    JinExtensionFrame (ambientBase T L) Z where
  total := ambientBase Y L
  i := (F).map j
  p := (F).map r

def jinPullFrame (E : JinExtensionFrame (ambientBase T L) Z)
    {W : Over (Spec (.of L))} [GrpObj W] [IsCommMonObj W]
    (u : W ⟶ E.total) (v : W ⟶ Z) (sq : IsPullback u v E.p n)
    (hz : E.i ≫ E.p = 1) : JinExtensionFrame (ambientBase T L) Z where
  total := W
  i := sq.lift E.i 1 (by rw [hz,MonObj.one_comp])
  p := v

theorem jinReadPullPic
    (r : Y ⟶ A.variety) [IsMonHom r] (j : T ⟶ Y) [IsMonHom j]
    [Mono ((F).map j)]
    (dst : ∀ W (z : W ⟶ ambientBase Y L), z ≫ (F).map r = 1 → ∃ w, w ≫ (F).map j = z)
    (Γ : Subgroup (L ≃ₐ[K] L)) (P : A.pointsOver L) (base : ∀ tau : Γ, tau • P = P)
    (H : PullIndex N P → JinExtensionFrame (ambientBase T L) Z)
    [∀ b, IsMonHom (H b).p]
    (extensions : Set (Quotient (jinExtensionSetoid (ambientBase T L) Z)))
    (pic : Quotient (jinExtensionSetoid (ambientBase T L) Z) → A.pointsOver L)
    (valid : ∀ b, jinExtensionClass (H b) ∈ extensions)
    (stable : ∀ tau : Γ, ∀ b, jinExtensionClass (jinTwistedFrame tau.val (H b)) ∈ extensions)
    (faithful : Set.InjOn pic extensions)
    (natural : ∀ tau : Γ, ∀ b, pic (jinExtensionClass (jinTwistedFrame tau.val (H b))) =
      tau • pic (jinExtensionClass (H b)))
    (label : ∀ b, pic (jinExtensionClass (H b)) = b.val)
    (X : PullIndex N P → Over (Spec (.of L))) [∀ b, GrpObj (X b)] [∀ b, IsCommMonObj (X b)]
    (u : ∀ b, X b ⟶ (H b).total) (v : ∀ b, X b ⟶ Z)
    [∀ b, IsMonHom (u b)] [∀ b, IsMonHom (v b)]
    (sq : ∀ b, IsPullback (u b) (v b) (H b).p n)
    (hz : ∀ b, (H b).i ≫ (H b).p = 1)
    (ground : jinExtensionClass (jinGroundFrame (L:=L) A r j) ∈ extensions)
    (target : pic (jinExtensionClass (jinGroundFrame (L:=L) A r j)) = P)
    (pull : ∀ b, jinExtensionClass (jinPullFrame A N (H b) (u b) (v b) (sq b) (hz b)) ∈ extensions)
    (mul : ∀ b, pic (jinExtensionClass (jinPullFrame A N (H b) (u b) (v b) (sq b) (hz b))) =
      N • pic (jinExtensionClass (H b)))
    (hp : ∀ b, curveHasSections (H b).p)
    (ka : ∀ b W (z : W ⟶ (H b).total), z ≫ (H b).p = 1 → ∃ w, w ≫ (H b).i = z)
    (q : PullIndex N P) :
    ∃ φ : ∀ b, X b ≅ ambientBase Y L, ∃ _ : ∀ b, IsMonHom (φ b).hom,
    (∀ b, (jinPullFrame A N (H b) (u b) (v b) (sq b) (hz b)).i ≫ (φ b).hom = (F).map j) ∧
    (∀ b, (φ b).hom ≫ (F).map r = v b) ∧
    let π := fun b => jinReadProjection (H b).p
    let read := fun b => jinReadComparison N (H b).p n (u b) (v b) (sq b) (jinReadMultiply A N) (φ b)
    (∀ b x, mapFieldPoints r (read b x) = nPullbackPr N (π b) x) ∧
    ∀ tau : Γ, let b := pullIndexTranslate N P base tau q
    ∃ lift : schemePoints (H q).total (fieldSource L) →+ schemePoints (H b).total (fieldSource L),
    ∃ comm : ∀ h, tau • π q h = π b (lift h),
    ∃ C : CurveTwistDiagram L (schemePoints Y Pts), ∀ x,
      C.Evaluates (tau • read q x) (read b (nPullbackMap N (π q) (π b) (pullBaseMap tau) lift comm x)) := by
  let i := fun b => (jinPullFrame A N (H b) (u b) (v b) (sq b) (hz b)).i
  have step (b : PullIndex N P) : ∃ φ : X b ≅ ambientBase Y L,
      IsMonHom φ.hom ∧ IsMonHom φ.inv ∧ i b ≫ φ.hom = (F).map j ∧ φ.hom ≫ (F).map r = v b := by
    have eq := faithful (pull b) ground (by rw [mul,label,target]; exact b.property)
    exact Quotient.exact eq
  choose φ hφ hinv ki qp using step
  letI := hφ
  refine ⟨φ,hφ,ki,qp,?_⟩
  exact jinReadPic A N r j dst Γ P base H extensions pic valid stable faithful natural label
    X u v sq i (fun b => (sq b).lift_fst _ _ _) (fun b => (sq b).lift_snd _ _ _) hp ka
    φ ki qp q
#print axioms jinReadPullPic
end
end Q484.JointCrystal
