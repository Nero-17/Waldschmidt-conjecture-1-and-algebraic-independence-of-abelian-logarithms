import Q484.JointCrystal.JinTwistLift
import Q484.JointCrystal.JinTwistPic
import Q484.JointCrystal.JinReadComparison
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {S A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] (σ : L ≃ₐ[K] L)
theorem jinTwistPicLift {M : Type} [AddCommGroup M] [DistribMulAction (L ≃ₐ[K] L) M]
    (N : ℕ) (P : M) (base : ∀ (tau : L ≃ₐ[K] L), tau • P = P)
    (H : PullIndex N P → JinExtensionFrame (ambientBase S L) (ambientBase A L))
    (extensions : Set (Quotient (jinExtensionSetoid (ambientBase S L) (ambientBase A L))))
    (pic : Quotient (jinExtensionSetoid (ambientBase S L) (ambientBase A L)) → M)
    (valid : ∀ r, jinExtensionClass (H r) ∈ extensions)
    (stable : ∀ (tau : L ≃ₐ[K] L), ∀ r, jinExtensionClass (jinTwistedFrame tau (H r)) ∈ extensions)
    (faithful : Set.InjOn pic extensions)
    (natural : ∀ (tau : L ≃ₐ[K] L), ∀ r, pic (jinExtensionClass (jinTwistedFrame tau (H r))) =
      tau • pic (jinExtensionClass (H r)))
    (label : ∀ r, pic (jinExtensionClass (H r)) = r.val)
    [∀ r, IsMonHom (H r).p] (q : PullIndex N P) :
    let F := H (pullIndexTranslate N P base σ q)
    ∃ δ : jinTwistBase σ (H q).total ≅ F.total, ∃ hδ : IsMonHom δ.hom, IsMonHom δ.inv ∧
      (jinTwistSection σ S ≫ (Over.pullback (jinSigma σ)).map (H q).i) ≫ δ.hom = F.i ∧
      δ.hom ≫ F.p = jinTwistArrow σ (H q).p ∧
      letI := hδ
      ∀ x, σ • jinReadProjection (H q).p x =
        jinReadProjection F.p (jinTwistLift σ δ.hom x) := by
  intro F
  obtain ⟨δ,hδ,hinv,hi,hp⟩ := jinTwistPicIndex σ N P base H extensions pic valid stable faithful natural label q
  refine ⟨δ,hδ,hinv,hi,hp,?_⟩
  letI := hδ
  exact jinTwistCommutes σ (jinReadProjection (H q).p) (jinReadProjection F.p)
    (jinTwistLift σ δ.hom) δ.hom (H q).p F.p
    ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
    ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
    (fun _ => rfl) (fun _ => rfl) hp (fun _ => rfl)
#print axioms jinTwistPicLift
end
end Q484.JointCrystal
