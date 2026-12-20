import Q484.Crystal.TwoOpenGlue
import Q484.HeightFull.ActualBostSectionGlue
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (B : Over (Spec (.of K)))
noncomputable section

def bostBaseOpen (U : B.left.Opens) : Over (Spec (.of K)) :=
  Over.mk (U.ι ≫ B.hom)

def bostBaseOpenMap (U : B.left.Opens) : bostBaseOpen B U ⟶ B :=
  Over.homMk U.ι rfl

def bostBaseOpenLE {W U : B.left.Opens} (h : W ≤ U) :
    bostBaseOpen B W ⟶ bostBaseOpen B U :=
  Over.homMk (B.left.homOfLE h) (by
    change _ ≫ U.ι ≫ B.hom = W.ι ≫ B.hom
    rw [← Category.assoc,Scheme.homOfLE_ι])

theorem bostBaseOpenSquare (U V : B.left.Opens) (cover : U ⊔ V = ⊤) :
    IsPushout (bostBaseOpenLE B (inf_le_left (a := U) (b := V)))
      (bostBaseOpenLE B inf_le_right) (bostBaseOpenMap B U) (bostBaseOpenMap B V) := by
  let a := bostBaseOpenLE B (inf_le_left (a := U) (b := V))
  let b := bostBaseOpenLE B (inf_le_right (a := U) (b := V))
  have w : a ≫ bostBaseOpenMap B U = b ≫ bostBaseOpenMap B V := by
    apply Over.OverMorphism.ext
    exact (isPullback_opens_inf U V).w
  have h (s : PushoutCocone a b) : ∃! f : B ⟶ s.pt,
      bostBaseOpenMap B U ≫ f = s.inl ∧ bostBaseOpenMap B V ≫ f = s.inr := by
    have g := Q484.Crystal.twoOpenGlue U V cover s.inl.left s.inr.left
      (congrArg (fun m => m.left) s.condition)
    obtain ⟨f,⟨hu,hv⟩,uniq⟩ := g
    have hf : f ≫ s.pt.hom = B.hom := by
      have e := Q484.Crystal.twoOpenGlue U V cover (U.ι ≫ B.hom)
        (V.ι ≫ B.hom) (by rw [← Category.assoc,← Category.assoc,
          Scheme.homOfLE_ι,Scheme.homOfLE_ι])
      refine e.unique ?_ ⟨rfl,rfl⟩
      constructor
      · rw [← Category.assoc,hu]
        exact Over.w s.inl
      · rw [← Category.assoc,hv]
        exact Over.w s.inr
    refine ⟨Over.homMk f hf,⟨Over.OverMorphism.ext hu,Over.OverMorphism.ext hv⟩,?_⟩
    intro m hm
    apply Over.OverMorphism.ext
    exact uniq m.left ⟨congrArg (fun z => z.left) hm.1,congrArg (fun z => z.left) hm.2⟩
  let d := fun s => (h s).exists.choose
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w d
    (fun s => (h s).exists.choose_spec.1) (fun s => (h s).exists.choose_spec.2)
    (fun s m hm hn => (h s).unique ⟨hm,hn⟩ (h s).exists.choose_spec))

#print axioms bostBaseOpenSquare

def bostBaseRestrict {X : Over (Spec (.of K))} (p : B ⟶ X) (U : X.left.Opens) :
    bostBaseOpen B (p.left ⁻¹ᵁ U) ⟶ bostBaseOpen X U := by
  have h : Set.range ((p.left ⁻¹ᵁ U).ι ≫ p.left) ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨p.left x.val,x.property⟩,rfl⟩
  let a := IsOpenImmersion.lift U.ι ((p.left ⁻¹ᵁ U).ι ≫ p.left) h
  have ha : a ≫ U.ι = (p.left ⁻¹ᵁ U).ι ≫ p.left := IsOpenImmersion.lift_fac _ _ _
  exact Over.homMk a (by
    change a ≫ U.ι ≫ X.hom = (p.left ⁻¹ᵁ U).ι ≫ B.hom
    rw [← Category.assoc,ha,Category.assoc,Over.w])

theorem bostBaseRestrict_fac {X : Over (Spec (.of K))} (p : B ⟶ X) (U : X.left.Opens) :
    bostBaseRestrict B p U ≫ bostBaseOpenMap X U =
      bostBaseOpenMap B (p.left ⁻¹ᵁ U) ≫ p := by
  apply Over.OverMorphism.ext
  unfold bostBaseRestrict
  exact IsOpenImmersion.lift_fac _ _ _

variable {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
local notation "X₀" => actualArrowTest L A.variety
local notation "p₀" => actualArrowFirst L A.variety

theorem actualBostSectionOpen (U V : A.variety.left.Opens) (cover : U ⊔ V = ⊤)
    (s : bostBaseOpen A.variety U ⟶ E.total) (t : bostBaseOpen A.variety V ⟶ E.total)
    (hs : s ≫ E.projection = bostBaseOpenMap A.variety U)
    (ht : t ≫ E.projection = bostBaseOpenMap A.variety V)
    (hd : E.degree = 1) :
    let P := (p₀).left ⁻¹ᵁ U
    let Q := (p₀).left ⁻¹ᵁ V
    let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
    let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
    let W := bostBaseOpen X₀ (P ⊓ Q)
    let x := bostBaseRestrict X₀ p₀ U ≫ s
    let y := bostBaseRestrict X₀ p₀ V ≫ t
    ∃ z : Γ(W.left,⊤), a ≫ x = (b ≫ y) * (E.kernel W (fun _ => z)).toMul ∧
      ∀ {H : Type} [AddCommGroup H] (δ : Γ(W.left,⊤) →+ H),
        (∀ q, δ q = 0 → ∃ h k, a.left.appTop h - b.left.appTop k = q) →
        δ z = 0 → actualBostSection E L := by
  intro P Q a b W x y
  have cov : P ⊔ Q = ⊤ := by
    apply top_unique
    intro w _
    have h : (p₀).left w ∈ U ⊔ V := by rw [cover]; trivial
    exact h
  have sq := bostBaseOpenSquare X₀ P Q cov
  have hx : x ≫ E.projection = bostBaseOpenMap X₀ P ≫ p₀ := by
    unfold x
    rw [Category.assoc,hs,bostBaseRestrict_fac]
  have hy : y ≫ E.projection = bostBaseOpenMap X₀ Q ≫ p₀ := by
    unfold y
    rw [Category.assoc,ht,bostBaseRestrict_fac]
  have e : (a ≫ x) ≫ E.projection = (b ≫ y) ≫ E.projection := by
    rw [Category.assoc a x E.projection,Category.assoc b y E.projection,hx,hy,
      ← Category.assoc a (bostBaseOpenMap X₀ P) p₀,
      ← Category.assoc b (bostBaseOpenMap X₀ Q) p₀]
    exact congrArg (fun f => f ≫ p₀) sq.w
  have h : E.project W (Additive.ofMul (a ≫ x) - Additive.ofMul (b ≫ y)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Additive.ofMul e
  obtain ⟨v,hv⟩ := (E.exactness W _).mp h
  let i : Fin E.degree := ⟨0,by omega⟩
  have eq : v = fun _ => v i := by
    funext j
    exact congrArg v (Fin.ext (by omega))
  have xy : a ≫ x = (b ≫ y) * (E.kernel W (fun _ => v i)).toMul := by
    rw [← eq,hv]
    apply Additive.ofMul.injective
    change Additive.ofMul (a ≫ x) = Additive.ofMul (b ≫ y) +
      (Additive.ofMul (a ≫ x) - Additive.ofMul (b ≫ y))
    abel
  refine ⟨v i,xy,?_⟩
  intro H inst δ exactness hz
  exact actualBostSectionGlue E a b _ _ sq x y hx hy (v i) xy δ exactness hz

#print axioms actualBostSectionOpen
end
end Q484.HeightFull
