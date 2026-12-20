import Q484.JointCrystal.ManyNodeSectionPure
import Q484.JointCrystal.ManyNodeSectionMarked
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open ManyNodeVectorModel
variable {K I Ω : Type} [Field K] [NumberField K] [LinearOrder I] [Fintype I] [Field Ω]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (Labels J i)]
local notation "Lab" => Labels J
theorem manyNodeActualRow (M₀ M₁ : ManyNodeVectorModel K) (R : I → M₁.E.points)
    (a₂ a₃ g₂ g₃ : K) (u t : ∀ i, Lab i → K)
    (W₀ W₁ : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H₀ : W₀.Point → ℝ) (H₁ : W₁.Point → ℝ)
    (par₀ : ∀ x y, H₀ (x+y) + H₀ (x-y) = 2*H₀ x + 2*H₀ y)
    (par₁ : ∀ x y, H₁ (x+y) + H₁ (x-y) = 2*H₁ x + 2*H₁ y)
    (r : I → W₁.Point) (marks₀ : ∀ i, Lab i → W₁.Point) (h₀ h₁ : ℝ)
    (diff₀ : ∀ P, |h (markedX P) - 2 * H₀ P| ≤ h₀)
    (diff₁ : ∀ P, |h (markedX P) - 2 * H₁ P| ≤ h₁)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    (f : F →+* Ω) (model₀ : (((markedShort a₂ a₃).baseChange F).map f).toAffine = W₀)
    (model₁ : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W₁)
    {Z : Type} [AddCommGroup Z] {N d : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (P Q : Z) (hQ : N • Q = P) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → M₁.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
    (mark : ∀ i, J i → M₁.A.pointsOver F)
    (φ₀ : M₀.A.pointsOver F →+ Point ((markedShort a₂ a₃).baseChange F)) (inj₀ : Function.Injective φ₀)
    (φ₁ : M₁.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (hn : ∀ i k, (2:ℕ) • mark i k ≠ 0)
    (hu : ∀ i l, markedX (φ₁ (mark i l)) = algebraMap K F (u (.inl i) l))
    (ht : ∀ i l, markedY (φ₁ (mark i l)) = algebraMap K F (t (.inl i) l))
    (hbase : ∀ i, abscissaLift f model₁ (φ₁ (M₁.E.project _
      (restrictPoints M₁.E.total (fieldPointArrow K F) (R i)))) = r i)
    (hP : ∀ i l, abscissaLift f model₁ (φ₁ (mark i l)) = marks₀ (.inl i) l)
    (tor : ZMod N → Z → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) → ∀ i, Lab i → F),
    let base := fun z i => M₁.E.project _ (p z i)
    let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx (manyNodeDoubleGood base mark)
    let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort a₂ a₃) (markedShort g₂ g₃) base mark φ₀ φ₁
        (vector M₀ M₁ β₀ β₁ p) tor)
    (∀ (m : ZMod N) z a b, N • z = m.val • P → Good (base z) mark →
      ∀ i l, jointEnvelope (fun w => tor m z a b (.inl i) l = w ∨ (tor m z a b (.inl i) l)⁻¹ = w) D) →
    ∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (C*(1+Real.log N)) := by
  obtain ⟨C₀,h₀',left⟩ := manyNodeSectionPure (I:=Fin 2) M₀.E M₀.e M₀.he M₀.s M₀.hs M₀.k M₀.c
    M₀.coeff M₀.model a₂ a₃ W₀ h hh norm H₀ par₀ h₀ diff₀
  obtain ⟨C₁,h₁',right⟩ := manyNodeSectionMarked (K:=J) M₁.E M₁.e M₁.he M₁.s M₁.hs M₁.k R M₁.c
    M₁.coeff M₁.model g₂ g₃ u t W₁ h hh norm H₁ par₁ r marks₀ h₁ diff₁ D hD
  refine ⟨C₁+C₀,add_nonneg h₁' h₀',?_⟩
  intro F _ _ _ dec
  have deq : dec = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dec
  intro f model₀ model₁ Z _ N d _ _ _ P Q hQ basis β₀ β₁ idx p hR mark φ₀ inj₀ φ₁ inj₁
    compat₀ compat₁ hn hu ht hbase hP tor base ok a units
  rw [add_mul]
  refine manyNodeMarkedRow P Q hQ basis β₀ β₁ idx (markedShort a₂ a₃) (markedShort g₂ g₃)
    base mark φ₀ φ₁ (vector M₀ M₁ β₀ β₁ p) tor _ _ ?_
  intro m z s b hz hs hb good u₁ u₀
  have hy (i : I) : N • p z i = m.val • restrictPoints M₁.E.total (fieldPointArrow K F) (R i) := by
    change (N • p z) i = _
    rw [← map_nsmul,hz,map_nsmul,Pi.smul_apply,hR]
  constructor
  · exact right F f model₁ N m.val (NeZero.pos N) m.val_lt.le (base z) (p z) (fun _ => rfl)
      b hb φ₁ inj₁ mark (vector M₀ M₁ β₀ β₁ p m z s b) (tor m z s b) good
      (fun hg => ⟨hg.1,hg.2.2⟩) hn hu ht hbase hP hy compat₁
      (fun _ => section_marked M₀ M₁ β₀ β₁ p m z s b) (fun _ => section_moving M₀ M₁ β₀ β₁ p m z s b)
      (fun hg => units m z s b hz hg.1)
  · exact left F f model₀ N m.val (NeZero.pos N) m.val_lt.le s φ₀ inj₀
      (fun i => vector M₀ M₁ β₀ β₁ p m z s b (.inr (false,i))) good
      (fun hg => hg.2.1) hs compat₀ (fun _ => section_fixed M₀ M₁ β₀ β₁ p m z s b)
#print axioms manyNodeActualRow
end Q484.JointCrystal
