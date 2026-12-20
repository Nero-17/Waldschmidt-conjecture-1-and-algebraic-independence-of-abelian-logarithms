import Q484.HeightFull.ActualUVUUnitOrigin
import Q484.HeightFull.ActualUVUAxis
open CategoryTheory.Limits Q484.AddGraph Q484.Main
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

local notation "σ" => A.variety.hom

theorem unitVUUOutput {X : D₀} [LocallyOfFiniteType X.hom]
    {S : Scheme.{0}} {U V : S.Opens}
    (π : X.left ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X)
    (o : (C₀).left ⟶ V.toScheme) (s : Γ(V.toScheme,⊤))
    (hs : o.appTop s = 0)
    (ho : o ≫ V.ι = (toUnit C₀ ≫ e).left ≫ π)
    (he : homOfVector o (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left)
    (B : (X ⊗ X).left.Opens)
    (hd : Dense (((lift (toUnit X ≫ e) (𝟙 X)).left ⁻¹ᵁ B : X.left.Opens) : Set X.left))
    (c : Correction U V π (fst X X).left (snd X X).left B)
    (a : B.toScheme ⟶ V.toScheme) (b : B.toScheme ⟶ U.toScheme)
    (ha : c.first = .inr a) (hb : c.secondInput = .inl b)
    (hz : ∃ t, c.value = a.appTop s*t)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (out : B.toScheme ⟶ U.toScheme)
    (hout : out ≫ U.ι = (B.ι ≫ m.left) ≫ π)
    (baseUnit : ∀ t : C₀ ⟶ X, (plus m (toUnit C₀ ≫ e) t).left ≫ π = t.left ≫ π)
    (hadd : B.ι ≫ m.left = homOfVector out (fun _ : Unit => z) ≫ i) :
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  let F := lift (toUnit X ≫ e) (𝟙 X)
  let W := F.left ⁻¹ᵁ B
  apply unitVUU π i j hj e m (fun p => p.left (⊥ : PrimeSpectrum ℂ) ∈ W)
  · exact complexTestOpen _ W hd (fun _ h => h)
  intro p hp
  have eq : p ≫ F = lift (toUnit C₀ ≫ e) p := by
    have ht : p ≫ toUnit X = toUnit C₀ := Subsingleton.elim _ _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [F,Category.assoc,lift_fst,← Category.assoc p (toUnit X),ht]
    · simp [F]
  have range : Set.range (p ≫ F).left ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim (show PrimeSpectrum ℂ from x) (⊥ : PrimeSpectrum ℂ)
    rw [hx]
    exact hp
  let r := IsOpenImmersion.lift B.ι (p ≫ F).left range
  have hr : r ≫ B.ι = (p ≫ F).left := IsOpenImmersion.lift_fac _ _ _
  have hf : r ≫ B.ι ≫ (fst X X).left = (toUnit C₀ ≫ e).left := by
    rw [← Category.assoc,hr,eq]
    exact congrArg (fun f => f.left) (lift_fst (toUnit C₀ ≫ e) p)
  have hg : r ≫ B.ι ≫ (snd X X).left = p.left := by
    rw [← Category.assoc,hr,eq]
    exact congrArg (fun f => f.left) (lift_snd (toUnit C₀ ≫ e) p)
  have hro : r ≫ a = o := by
    apply (cancel_mono V.ι).mp
    have h := c.first_eq
    rw [ha] at h
    change a ≫ V.ι = _ at h
    rw [Category.assoc,h,← Category.assoc,hf,ho]
  refine unitVUURead i j c z hc a b ha hb (a.appTop s) hz r ?_ _ _ _ hf hg ?_ ?_
  · have h := congrArg (fun f => f.appTop s) hro
    exact h.trans hs
  · rw [hro]; exact he
  · have hbo : r ≫ b = r ≫ out := by
      apply (cancel_mono U.ι).mp
      have h := c.second_eq
      rw [hb] at h
      change b ≫ U.ι = _ at h
      rw [Category.assoc,h,← Category.assoc,hg,Category.assoc,hout,
          ← Category.assoc,← Category.assoc,hr,eq]
      exact (baseUnit p).symm
    have heq := represented_pre U V i j r (.inl b) z
    have heq' := represented_pre U V i j r (.inl out) z
    simp only [restrictInput,represented,hbo] at heq heq'
    rw [← heq,heq',← hadd,← Category.assoc,hr,eq]; rfl

theorem unitVUUOriginOutput {X : D₀} [LocallyOfFiniteType X.hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {W : A.variety.left.Opens}
    (π : X ⟶ A.variety) (i : 𝔸(Unit; W.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π.left)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (m : X ⊗ X ⟶ X)
    (B : (X ⊗ X).left.Opens)
    (c : Correction W (actionPolarOpen f d) π.left (fst X X).left (snd X X).left B)
    (a : B.toScheme ⟶ (actionPolarOpen f d).toScheme) (b : B.toScheme ⟶ W.toScheme)
    (ha : c.first = .inr a) (hb : c.secondInput = .inl b)
    (hz : ∃ t, c.value = a.appTop (actionPolarParam f d)*t)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (out : B.toScheme ⟶ W.toScheme)
    (hout : out ≫ W.ι = (B.ι ≫ m.left) ≫ π.left)
    (baseUnit : ∀ t : C₀ ⟶ X, (plus m (toUnit C₀ ≫ actualBostKernelPoint π (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0) t).left ≫ π.left = t.left ≫ π.left)
    (hadd : B.ι ≫ m.left = homOfVector out (fun _ : Unit => z) ≫ i) :
    let e := actualBostKernelPoint π (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    Dense (((lift (toUnit X ≫ e) (𝟙 X)).left ⁻¹ᵁ B : X.left.Opens) : Set X.left) →
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  intro e hd
  have he : homOfVector ((C₀).hom ≫ o) (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left := by
    have hn := actualBostKernelNatural π (actionPolarOpen f d) j hj o ho (toUnit C₀) 0
    rw [map_zero] at hn
    first | exact congrArg (fun t => t.left) hn | exact congrArg (fun t => t.left) hn.symm
  refine unitVUUOutput π.left i j hj e m ((C₀).hom ≫ o) (actionPolarParam f d)
    ?_ ?_ he B hd c a b ha hb hz z hc out hout baseUnit hadd
  · rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,actualBostKernelParam f d o ho h pivot,map_zero]
  · rw [← he,Category.assoc (homOfVector _ _),← hj.w,← Category.assoc (homOfVector _ _),homOfVector_over]

theorem axisDense {X : D₀} [LocallyOfFiniteType X.hom]
    {T : Scheme.{0}} (F : X.left ⟶ T) (L B : T.Opens)
    (s : Γ(L.toScheme,⊤))
    (hd : Dense ((F ⁻¹ᵁ L : X.left.Opens) : Set X.left))
    (zero : ∀ (p : C₀ ⟶ X) (z : (C₀).left ⟶ L.toScheme), z ≫ L.ι = p.left ≫ F → z.appTop s = 0)
    (mem : ∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop s = 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι) :
    Dense ((F ⁻¹ᵁ B : X.left.Opens) : Set X.left) := by
  have dn := complexTestOpen (T:=X) (fun p => p.left (⊥ : PrimeSpectrum ℂ) ∈ F ⁻¹ᵁ L)
    (F ⁻¹ᵁ L) hd (fun _ h => h)
  intro x
  apply closure_mono _ (dn x)
  rintro _ ⟨⟨p,hp⟩,rfl⟩
  have incl : Set.range (p.left ≫ F) ⊆ Set.range L.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    have hy : y = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim (show PrimeSpectrum ℂ from y) (⊥ : PrimeSpectrum ℂ)
    rw [hy]
    exact hp
  let z := IsOpenImmersion.lift L.ι (p.left ≫ F) incl
  have hz : z ≫ L.ι = p.left ≫ F := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t,ht⟩ := mem z (zero p z hz)
  change (p.left ≫ F) (⊥ : PrimeSpectrum ℂ) ∈ B
  rw [← hz,← ht]
  exact (t (⊥ : PrimeSpectrum ℂ)).property

variable {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "P₀" => (pairBase π σ)
theorem unitVUUAxis {L : (pullback σ σ).Opens} [LocallyOfFiniteType (X₀).hom]
    (f : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f] (d : K)
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ f ⁻¹ᵁ U K 1)
    (pivot : pivotRatios f 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    {W : A.variety.left.Opens}
    (i : 𝔸(Unit; W.toScheme) ⟶ E)
    (j : 𝔸(Unit; (actionPolarOpen f d).toScheme) ⟶ E)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen f d).toScheme) ↘ (actionPolarOpen f d).toScheme)
      j (actionPolarOpen f d).ι π)
    (o : Spec (.of K) ⟶ (actionPolarOpen f d).toScheme)
    (ho : o ≫ (actionPolarOpen f d).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    (k : K) (he : f ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range f = ↑(vectorCubicSet k d))
    (v : L.toScheme ⟶ (actionPolarOpen f d).toScheme) (u : L.toScheme ⟶ W.toScheme)
    (hv : v ≫ (actionPolarOpen f d).ι = L.ι ≫ pullback.fst σ σ)
    (hu : u ≫ W.ι = L.ι ≫ pullback.snd σ σ)
    (x y : Γ(W.toScheme,⊤)) :
    let pr : X₀ ⟶ A.variety := Over.homMk π rfl
    let e := actualBostKernelPoint pr (actionPolarOpen f d) j hj o ho (𝟙_ D₀) 0
    let F := (lift (toUnit X₀ ≫ e) (𝟙 X₀)).left ≫ P₀
    Dense ((F ⁻¹ᵁ L : E.Opens) : Set E) →
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection W (actionPolarOpen f d) σ B),
      p ≫ L.ι = B.ι ∧ Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) ∧
      ∀ (g : (P₀ ⁻¹ᵁ B).toScheme ⟶ B.toScheme)
        (hg : g ≫ B.ι = (P₀ ⁻¹ᵁ B).ι ≫ P₀)
        (m : X₀ ⊗ X₀ ⟶ X₀) (z : Γ((P₀ ⁻¹ᵁ B).toScheme,⊤)),
        Computes i j (pullCorrection π σ (L := P₀ ⁻¹ᵁ B) c g hg) z →
        ∀ out : (P₀ ⁻¹ᵁ B).toScheme ⟶ W.toScheme,
        out ≫ W.ι = ((P₀ ⁻¹ᵁ B).ι ≫ m.left) ≫ π →
        m ≫ pr = (fst X₀ X₀ ≫ pr) * (snd X₀ X₀ ≫ pr) →
        (P₀ ⁻¹ᵁ B).ι ≫ m.left = homOfVector out (fun _ : Unit => z) ≫ i →
        ComplexTest (fun t : C₀ ⟶ X₀ => plus m (toUnit C₀ ≫ e) t = t) := by
  intro pr e F hd
  obtain ⟨B,p,c,hp,hv',hu',⟨t,ht⟩,_,mem⟩ := actualVUUAxis f k d he image v u hv hu x y
  have dn : Dense ((F ⁻¹ᵁ B : E.Opens) : Set E) := by
    refine axisDense (X:=X₀) F L B _ hd ?_ mem
    intro q r hr
    have eq : F ≫ pullback.fst σ σ = (toUnit X₀ ≫ e).left ≫ π := by
      unfold F pairBase
      rw [Category.assoc,pullback.lift_fst,← Category.assoc]
      exact congrArg (fun g : X₀ ⟶ X₀ => g.left ≫ π) (lift_fst (toUnit X₀ ≫ e) (𝟙 X₀))
    have proj : (toUnit X₀ ≫ e).left ≫ π = (1 : X₀ ⟶ A.variety).left := by
      have hpr : e ≫ pr = 1 := Over.OverMorphism.ext (actualBostKernelProjection pr _ j hj o ho _ 0)
      change ((toUnit X₀ ≫ e) ≫ pr).left = _
      rw [Category.assoc,hpr,MonObj.comp_one]
    have hro : r ≫ v = (C₀).hom ≫ o := by
      apply (cancel_mono (actionPolarOpen f d).ι).mp
      rw [Category.assoc,hv,← Category.assoc,hr,Category.assoc,eq,proj,actualBostKernelOrigin _ o ho]
      exact congrArg (fun g => g.left) (MonObj.comp_one (M := A.variety) q)
    have hz := congrArg (fun a => a.appTop (actionPolarParam f d)) hro
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,actualBostKernelParam f d o ho h pivot,map_zero] at hz
    exact hz
  refine ⟨B,p,c,hp,dn,?_⟩
  intro g hg m z hc out hout base hm
  refine unitVUUOriginOutput f d h pivot pr i j hj o ho m _ _ (g ≫ p ≫ v) (g ≫ p ≫ u) ?_ ?_ ?_ z hc out hout ?_ hm dn
  · simp only [pullCorrection,hv',restrictInput]
  · simp only [pullCorrection,hu',restrictInput]
  · refine ⟨g.appTop t,?_⟩
    simp only [pullCorrection,ht,map_mul,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  · intro q
    have hpr : e ≫ pr = 1 := Over.OverMorphism.ext (actualBostKernelProjection pr _ j hj o ho _ 0)
    have hh : plus m (toUnit C₀ ≫ e) q ≫ pr = q ≫ pr := by
      unfold plus
      rw [Category.assoc,base,MonObj.comp_mul,← Category.assoc,lift_fst,
        ← Category.assoc (lift _ _),lift_snd,Category.assoc,hpr,MonObj.comp_one,one_mul]
    exact congrArg (fun g => g.left) hh
#print axioms unitVUUAxis
end
end Q484.HeightFull.ActualVectorAtlas
