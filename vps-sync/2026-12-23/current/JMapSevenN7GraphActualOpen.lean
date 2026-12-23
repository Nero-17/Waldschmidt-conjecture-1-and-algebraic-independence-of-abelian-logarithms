import Q484.AddGraph.Standard
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
variable {K : Type} [Field K]
private abbrev box (K R : Type) [Field K] [CommRing R] [Algebra K R] :=
  Over.mk (chartBase K R)

section Binary
variable (R S : Type) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
private abbrev leftBox : box K (R ⊗[K] S) ⟶ box K R :=
  chartPull (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] S)
private abbrev rightBox : box K (R ⊗[K] S) ⟶ box K S :=
  chartPull (Algebra.TensorProduct.includeRight : S →ₐ[K] R ⊗[K] S)
variable {R S} {Z : Over (Spec (.of K))}
private theorem pairLift (x : Z ⟶ box K R) (y : Z ⟶ box K S) :
    ∃ z : Z ⟶ box K (R ⊗[K] S),
      z ≫ leftBox R S = x ∧ z ≫ rightBox R S = y := by
  let t := pullback.lift (f := chartBase K R) (g := chartBase K S)
    x.left y.left ((Over.w x).trans (Over.w y).symm)
  have ht : t ≫ pullback.fst _ _ = x.left := pullback.lift_fst _ _ _
  have hu : t ≫ pullback.snd _ _ = y.left := pullback.lift_snd _ _ _
  have hw : (t ≫ (pullbackSpecIso K R S).hom) ≫ chartBase K (R ⊗[K] S) = Z.hom := by
    rw [Category.assoc,pullbackSpecIso_hom_base,← Category.assoc,ht]
    exact Over.w x
  refine ⟨Over.homMk _ hw,Over.OverMorphism.ext ?_,Over.OverMorphism.ext ?_⟩
  · exact (Category.assoc t _ _).trans
      ((congrArg (fun z => t ≫ z) (pullbackSpecIso_hom_fst K R S)).trans ht)
  · exact (Category.assoc t _ _).trans
      ((congrArg (fun z => t ≫ z) (pullbackSpecIso_hom_snd K R S)).trans hu)

private theorem pairExt (x y : Z ⟶ box K (R ⊗[K] S))
    (h : x ≫ leftBox R S = y ≫ leftBox R S)
    (k : x ≫ rightBox R S = y ≫ rightBox R S) : x = y := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (pullbackSpecIso K R S).inv).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,pullbackSpecIso_inv_fst]
    exact congrArg (fun q => q.left) h
  · rw [Category.assoc,Category.assoc,pullbackSpecIso_inv_snd]
    exact congrArg (fun q => q.left) k
end Binary

private theorem chartComp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) :
    chartPull (g.comp f) = chartPull g ≫ chartPull f := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp]
  rfl

section TripleBox
variable (B : Fin 3 → Type) [∀ i,CommRing (B i)] [∀ i,Algebra K (B i)]
private theorem proj0 : proj (K := K) B 0 =
    leftBox (B 0 ⊗[K] B 1) (B 2) ≫ leftBox (B 0) (B 1) := by
  exact chartComp (Algebra.TensorProduct.includeLeft : B 0 →ₐ[K] B 0 ⊗[K] B 1)
    (Algebra.TensorProduct.includeLeft : (B 0 ⊗[K] B 1) →ₐ[K] Triple K B)
private theorem proj1 : proj (K := K) B 1 =
    leftBox (B 0 ⊗[K] B 1) (B 2) ≫ rightBox (B 0) (B 1) := by
  exact chartComp (Algebra.TensorProduct.includeRight : B 1 →ₐ[K] B 0 ⊗[K] B 1)
    (Algebra.TensorProduct.includeLeft : (B 0 ⊗[K] B 1) →ₐ[K] Triple K B)
private theorem proj2 : proj (K := K) B 2 =
    rightBox (B 0 ⊗[K] B 1) (B 2) := rfl

private theorem tripleLift {Z : Over (Spec (.of K))}
    (y : ∀ t, Z ⟶ factor (K := K) B t) :
    ∃ z : Z ⟶ productChart (K := K) B, ∀ t, z ≫ proj B t = y t := by
  obtain ⟨u,h0,h1⟩ := pairLift (y 0) (y 1)
  obtain ⟨v,hv,h2⟩ := pairLift u (y 2)
  refine ⟨v,?_⟩
  intro t
  fin_cases t
  · change v ≫ proj B 0 = y 0
    rw [proj0,← Category.assoc,hv,h0]
  · change v ≫ proj B 1 = y 1
    rw [proj1,← Category.assoc,hv,h1]
  · exact h2

private theorem tripleExt {Z : Over (Spec (.of K))}
    (x y : Z ⟶ productChart (K := K) B)
    (h : ∀ t, x ≫ proj B t = y ≫ proj B t) : x = y := by
  apply pairExt (R := B 0 ⊗[K] B 1) (S := B 2)
  · apply pairExt (R := B 0) (S := B 1)
    · simpa only [proj0,Category.assoc] using h 0
    · simpa only [proj1,Category.assoc] using h 1
  · exact h 2
end TripleBox

private theorem liftOpenOver {X Y Z : Over (Spec (.of K))} (i : Y ⟶ X)
    [IsOpenImmersion i.left] (f : Z ⟶ X) (h : Set.range f.left ⊆ Set.range i.left) :
    ∃ g : Z ⟶ Y, g ≫ i = f := by
  let g := IsOpenImmersion.lift i.left f.left h
  have hg : g ≫ i.left = f.left := IsOpenImmersion.lift_fac _ _ _
  have hw : g ≫ Y.hom = Z.hom := by
    rw [← Over.w i,← Category.assoc,hg,Over.w]
  exact ⟨Over.homMk g hw,Over.OverMorphism.ext hg⟩

private theorem cancelLeftMono {X Y Z : Over (Spec (.of K))} (i : Y ⟶ X)
    [Mono i.left] {f g : Z ⟶ Y} (h : f ≫ i = g ≫ i) : f = g :=
  Over.OverMorphism.ext ((cancel_mono i.left).mp (congrArg (fun z => z.left) h))

variable {I : Type} (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)
abbrev n7Square := A.variety ⨯ A.variety
def n7Leg : Fin 3 → (n7Square A ⟶ A.variety) :=
  ![prod.fst,prod.snd,prod.fst * prod.snd]

def n7ActualOpen : (n7Square A).left.Opens :=
  ((n7Leg A 0).left ⁻¹ᵁ (e ⁻¹ᵁ U K (a 0))) ⊓
  ((n7Leg A 1).left ⁻¹ᵁ (e ⁻¹ᵁ U K (a 1))) ⊓
  ((n7Leg A 2).left ⁻¹ᵁ (e ⁻¹ᵁ U K (a 2)))

abbrev n7ActualObject := Over.mk ((n7ActualOpen A e a).ι ≫ (n7Square A).hom)
def n7ActualInclusion : n7ActualObject A e a ⟶ n7Square A :=
  Over.homMk (n7ActualOpen A e a).ι rfl

private theorem chartRange (t : Fin 3) :
    Set.range (chartMap A e a t).left = (e ⁻¹ᵁ U K (a t) : Set A.variety.left) :=
  ((affine_U K (a t)).preimage e).range_fromSpec

private theorem chartOpen (t : Fin 3) : IsOpenImmersion (chartMap A e a t).left := by
  change IsOpenImmersion ((affine_U K (a t)).preimage e).fromSpec
  infer_instance

private theorem actualForward (D : Standard A e a) :
    ∃ f : n7ActualObject A e a ⟶ D.T, ∀ t,
      f ≫ D.p t ≫ chartMap A e a t = n7ActualInclusion A e a ≫ n7Leg A t := by
  let i := n7ActualInclusion A e a
  have lift (t : Fin 3) : ∃ g : n7ActualObject A e a ⟶ chartObj A e a t,
      g ≫ chartMap A e a t = i ≫ n7Leg A t := by
    haveI := chartOpen A e a t
    apply liftOpenOver
    rw [chartRange]
    rintro _ ⟨z,rfl⟩
    have hz : i.left z ∈ Set.range (n7ActualOpen A e a).ι := ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι] at hz
    fin_cases t
    · exact hz.1.1
    · exact hz.1.2
    · exact hz.2
  choose g hg using lift
  obtain ⟨v,hv⟩ := tripleLift (rings A e a) g
  have h (t : Fin 3) : v ≫ proj (rings A e a) t ≫ chartMap A e a t = i ≫ n7Leg A t := by
    rw [← Category.assoc,hv,hg]
  obtain ⟨f,hf⟩ := D.lift _ v (by
    rw [MonObj.comp_mul,h,h,h]
    change (i ≫ prod.fst) * (i ≫ prod.snd) = i ≫ (prod.fst * prod.snd)
    rw [MonObj.comp_mul])
  refine ⟨f,fun t => ?_⟩
  rw [Model.p,Category.assoc D.m,← Category.assoc f D.m,hf]
  exact h t

private theorem actualBackward (D : Standard A e a) :
    ∃ g : D.T ⟶ n7ActualObject A e a, ∀ t,
      g ≫ n7ActualInclusion A e a ≫ n7Leg A t = D.p t ≫ chartMap A e a t := by
  let y := fun t => D.p t ≫ chartMap A e a t
  let z : D.T ⟶ n7Square A := prod.lift (y 0) (y 1)
  have hy (t : Fin 3) : z ≫ n7Leg A t = y t := by
    fin_cases t
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
    · change z ≫ (prod.fst * prod.snd) = y 2
      rw [MonObj.comp_mul]
      have h0 : z ≫ prod.fst = y 0 := prod.lift_fst _ _
      have h1 : z ≫ prod.snd = y 1 := prod.lift_snd _ _
      rw [h0,h1]
      exact D.addition
  have hz (t : Fin 3) (x : D.T.left) :
      (n7Leg A t).left (z.left x) ∈ (e ⁻¹ᵁ U K (a t)) := by
    change (z ≫ n7Leg A t).left x ∈ (e ⁻¹ᵁ U K (a t))
    rw [hy]
    have hr : (y t).left x ∈ Set.range (chartMap A e a t).left :=
      ⟨(D.p t).left x,rfl⟩
    rw [chartRange] at hr
    exact hr
  let i := n7ActualInclusion A e a
  haveI : IsOpenImmersion i.left := by
    change IsOpenImmersion (n7ActualOpen A e a).ι
    infer_instance
  obtain ⟨g,hg⟩ := liftOpenOver i z (by
    change Set.range z.left ⊆ Set.range (n7ActualOpen A e a).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨hz 0 x,hz 1 x⟩,hz 2 x⟩)
  refine ⟨g,fun t => ?_⟩
  change g ≫ i ≫ n7Leg A t = y t
  rw [← Category.assoc,hg,hy]

theorem n7GraphActualOpen (D : Standard A e a) :
    ∃ u : n7ActualObject A e a ≅ D.T, ∀ t,
      u.hom ≫ D.p t ≫ chartMap A e a t = n7ActualInclusion A e a ≫ n7Leg A t ∧
      u.inv ≫ n7ActualInclusion A e a ≫ n7Leg A t = D.p t ≫ chartMap A e a t := by
  obtain ⟨f,hf⟩ := actualForward A e a D
  obtain ⟨g,hg⟩ := actualBackward A e a D
  have fg : f ≫ g = 𝟙 _ := by
    haveI : IsOpenImmersion (n7ActualInclusion A e a).left := by
      change IsOpenImmersion (n7ActualOpen A e a).ι
      infer_instance
    apply cancelLeftMono (n7ActualInclusion A e a)
    rw [Category.id_comp]
    have hh (t : Fin 3) : ((f ≫ g) ≫ n7ActualInclusion A e a) ≫ n7Leg A t =
        n7ActualInclusion A e a ≫ n7Leg A t := by
      rw [Category.assoc,Category.assoc,hg,hf]
    exact prod.hom_ext (hh 0) (hh 1)
  have gf : g ≫ f = 𝟙 _ := by
    apply cancelLeftMono D.m
    rw [Category.id_comp]
    apply tripleExt (rings A e a)
    intro t
    haveI := chartOpen A e a t
    apply cancelLeftMono (chartMap A e a t)
    change (((g ≫ f) ≫ D.m) ≫ proj (rings A e a) t) ≫ chartMap A e a t =
      D.p t ≫ chartMap A e a t
    rw [Category.assoc (g ≫ f) D.m,← (show D.p t = D.m ≫ proj (rings A e a) t from rfl),
      Category.assoc,Category.assoc,hf,hg]
  exact ⟨⟨f,g,fg,gf⟩,fun t => ⟨hf t,hg t⟩⟩
end
end Q484.PackSeven
