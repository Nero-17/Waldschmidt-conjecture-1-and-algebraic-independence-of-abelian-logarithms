import Q484.JointCrystal.JinTwistCoordinates
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] {T B : Over (Spec (.of L))}

structure JinExtensionFrame (T B : Over (Spec (.of L))) where
  total : Over (Spec (.of L))
  [grp : GrpObj total]
  [comm : IsCommMonObj total]
  i : T ⟶ total
  p : total ⟶ B

attribute [instance] JinExtensionFrame.grp JinExtensionFrame.comm

def jinExtensionRel (E F : JinExtensionFrame T B) : Prop :=
  ∃ δ : E.total ≅ F.total, IsMonHom δ.hom ∧ IsMonHom δ.inv ∧
    E.i ≫ δ.hom = F.i ∧ δ.hom ≫ F.p = E.p

def jinExtensionSetoid (T B : Over (Spec (.of L))) : Setoid (JinExtensionFrame T B) where
  r := jinExtensionRel
  iseqv := by
    constructor
    · intro E
      exact ⟨Iso.refl _,by change IsMonHom (𝟙 E.total); infer_instance,by change IsMonHom (𝟙 E.total); infer_instance,Category.comp_id _,Category.id_comp _⟩
    · rintro E F ⟨δ,h,k,hi,hp⟩
      refine ⟨δ.symm,k,h,?_,?_⟩
      · change F.i ≫ δ.inv = E.i
        rw [← hi,Category.assoc,δ.hom_inv_id,Category.comp_id]
      · change δ.inv ≫ E.p = F.p
        rw [← hp,← Category.assoc,δ.inv_hom_id,Category.id_comp]
    · rintro E F R ⟨δ,h,k,hi,hp⟩ ⟨ε,h',k',hi',hp'⟩
      refine ⟨δ ≪≫ ε,by change IsMonHom (δ.hom ≫ ε.hom); infer_instance,by change IsMonHom (ε.inv ≫ δ.inv); infer_instance,?_,?_⟩
      · change E.i ≫ δ.hom ≫ ε.hom = R.i
        rw [← Category.assoc,hi,hi']
      · change (δ.hom ≫ ε.hom) ≫ R.p = E.p
        rw [Category.assoc,hp',hp]

def jinExtensionClass (E : JinExtensionFrame T B) : Quotient (jinExtensionSetoid T B) :=
  Quotient.mk _ E

variable {K : Type} [Field K] [Algebra K L]
  {S A : Over (Spec (.of K))} (σ : L ≃ₐ[K] L)

def jinTwistedFrame (E : JinExtensionFrame (ambientBase S L) (ambientBase A L)) :
    JinExtensionFrame (ambientBase S L) (ambientBase A L) where
  total := jinTwistBase σ E.total
  i := jinTwistSection σ S ≫ (Over.pullback (jinSigma σ)).map E.i
  p := jinTwistArrow σ E.p

theorem jinTwistPic {P : Type*} [MulAction (L ≃ₐ[K] L) P]
    (E F : JinExtensionFrame (ambientBase S L) (ambientBase A L))
    (pic : Quotient (jinExtensionSetoid (ambientBase S L) (ambientBase A L)) → P)
    (natural : pic (jinExtensionClass (jinTwistedFrame σ E)) = σ • pic (jinExtensionClass E))
    (extensions : Set (Quotient (jinExtensionSetoid (ambientBase S L) (ambientBase A L))))
    (validE : jinExtensionClass (jinTwistedFrame σ E) ∈ extensions)
    (validF : jinExtensionClass F ∈ extensions)
    (faithful : Set.InjOn pic extensions)
    (q : P) (he : pic (jinExtensionClass E) = q) (hf : pic (jinExtensionClass F) = σ • q) :
    ∃ δ : jinTwistBase σ E.total ≅ F.total, IsMonHom δ.hom ∧ IsMonHom δ.inv ∧
      (jinTwistSection σ S ≫ (Over.pullback (jinSigma σ)).map E.i) ≫ δ.hom = F.i ∧
      δ.hom ≫ F.p = jinTwistArrow σ E.p := by
  have eq : jinExtensionClass (jinTwistedFrame σ E) = jinExtensionClass F :=
    faithful validE validF (by rw [natural,he,hf])
  exact Quotient.exact eq
open Q484.Height
theorem jinTwistPicIndex {M : Type} [AddCommGroup M] [DistribMulAction (L ≃ₐ[K] L) M]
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
    (q : PullIndex N P) :
    let F := H (pullIndexTranslate N P base σ q)
    ∃ δ : jinTwistBase σ (H q).total ≅ F.total, IsMonHom δ.hom ∧ IsMonHom δ.inv ∧
      (jinTwistSection σ S ≫ (Over.pullback (jinSigma σ)).map (H q).i) ≫ δ.hom = F.i ∧
      δ.hom ≫ F.p = jinTwistArrow σ (H q).p :=
  jinTwistPic σ (H q) (H (pullIndexTranslate N P base σ q)) pic (natural σ q)
    extensions (stable σ q) (valid _) faithful q.val (label q) (label _)
#print axioms jinTwistPicIndex
#print axioms jinTwistPic
end
end Q484.JointCrystal
