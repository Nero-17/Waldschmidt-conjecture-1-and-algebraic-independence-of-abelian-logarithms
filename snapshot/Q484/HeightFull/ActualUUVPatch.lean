import Q484.HeightFull.ActualUUVComputed
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

theorem inverseUUVPatch {X : D₀} [LocallyOfFiniteType X.hom]
    {S : Scheme.{0}} {U V : S.Opens}
    (π : X.left ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X) (n : X ⟶ X)
    (o : (C₀).left ⟶ V.toScheme) (s : Γ(V.toScheme,⊤))
    (hs : o.appTop s = 0)
    (he : homOfVector o (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left)
    (nu : U.toScheme ⟶ U.toScheme)
    (p : (π ⁻¹ᵁ U).toScheme ⟶ U.toScheme)
    (t : Γ((π ⁻¹ᵁ U).toScheme,⊤))
    (readU : ∀ {T : Scheme.{0}} (a : T ⟶ (π ⁻¹ᵁ U).toScheme),
      homOfVector (a ≫ p) (fun _ : Unit => a.appTop t) ≫ i = a ≫ (π ⁻¹ᵁ U).ι)
    (negU : (π ⁻¹ᵁ U).ι ≫ n.left = homOfVector (p ≫ nu) (fun _ : Unit => -t) ≫ i)
    (B : (X ⊗ X).left.Opens)
    (hd : Dense (((lift (𝟙 X) n).left ⁻¹ᵁ B : X.left.Opens) : Set X.left))
    (c : Correction U V π (fst X X).left (snd X X).left B)
    (a b : B.toScheme ⟶ U.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (ha : c.first = .inl a) (hb : c.secondInput = .inl b)
    (hz : ∀ r : (C₀).left ⟶ B.toScheme, (r ≫ q).appTop s = 0 → r.appTop c.value = 0)
    (out : ∀ r : (C₀).left ⟶ B.toScheme, ∀ x : C₀ ⟶ X,
      r ≫ B.ι = (lift x (x ≫ n)).left → r ≫ q = o)
    (z : Γ(B.toScheme,⊤)) (hc : Computes i j c z)
    (hadd : B.ι ≫ m.left = homOfVector q (fun _ : Unit => z) ≫ j) :
    ComplexTest (fun x : C₀ ⟶ X => plus m x (x ≫ n) = toUnit C₀ ≫ e) := by
  let F := lift (𝟙 X) n
  apply complexTestOpen _ (F.left ⁻¹ᵁ B) hd
  intro x hx
  have eq : x ≫ F = lift x (x ≫ n) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [F]
  have range : Set.range (x ≫ F).left ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v,rfl⟩
    have hv : (v : PrimeSpectrum ℂ) = (⊥ : PrimeSpectrum ℂ) :=
      @Subsingleton.elim (PrimeSpectrum ℂ) _ v (⊥ : PrimeSpectrum ℂ)
    rw [hv]
    exact hx
  let r := IsOpenImmersion.lift B.ι (x ≫ F).left range
  have hr : r ≫ B.ι = (lift x (x ≫ n)).left := (IsOpenImmersion.lift_fac _ _ range).trans
    (congrArg (fun w => w.left) eq)
  have hf : r ≫ B.ι ≫ (fst X X).left = x.left := by
    rw [← Category.assoc,hr]
    exact congrArg (fun f => f.left) (lift_fst x (x ≫ n))
  have hg : r ≫ B.ι ≫ (snd X X).left = (x ≫ n).left := by
    rw [← Category.assoc,hr]
    exact congrArg (fun f => f.left) (lift_snd x (x ≫ n))
  have h1 := c.first_eq
  have h2 := c.second_eq
  rw [ha] at h1
  rw [hb] at h2
  change a ≫ U.ι = _ at h1
  change b ≫ U.ι = _ at h2
  have fa : (r ≫ a) ≫ U.ι = x.left ≫ π := by rw [Category.assoc,h1,← Category.assoc,hf]
  have fb : (r ≫ b) ≫ U.ι = (x ≫ n).left ≫ π := by rw [Category.assoc,h2,← Category.assoc,hg]
  let L := π ⁻¹ᵁ U
  have hl : Set.range x.left ⊆ Set.range L.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v,rfl⟩
    change (x.left ≫ π) v ∈ U
    rw [← fa]
    exact ((r ≫ a) v).property
  let l := IsOpenImmersion.lift L.ι x.left hl
  have el : l ≫ L.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  have first := (readU l).trans el
  have second : homOfVector ((l ≫ p) ≫ nu) (fun _ : Unit => -(l.appTop t)) ≫ i =
      (x ≫ n).left := by
    change _ = x.left ≫ n.left
    rw [← el,Category.assoc l L.ι]
    change _ = l ≫ (π ⁻¹ᵁ U).ι ≫ n.left
    rw [negU,← Category.assoc,pullCoord]
    simp only [Category.assoc,map_neg]
  have footEq (f : (C₀).left ⟶ U.toScheme) (v : Γ((C₀).left,⊤)) :
      (homOfVector f (fun _ : Unit => v) ≫ i) ≫ π = f ≫ U.ι := by
    rw [Category.assoc,← hi.w,← Category.assoc,homOfVector_over]
  have ea : r ≫ a = l ≫ p := by
    apply (cancel_mono U.ι).mp
    rw [fa,← footEq (l ≫ p) (l.appTop t),first]
  have eb : r ≫ b = (l ≫ p) ≫ nu := by
    apply (cancel_mono U.ι).mp
    rw [fb,← footEq ((l ≫ p) ≫ nu) (-(l.appTop t)),second]
  have eo := out r x hr
  have val := actualUUVComputed i j hi c r q m.left z hc hadd (l ≫ p) ((l ≫ p) ≫ nu)
    (l.appTop t) (-(l.appTop t)) (by rw [ha,restrictInput,ea]) (by rw [hb,restrictInput,eb])
    (first.trans hf.symm) (second.trans hg.symm) (hz r (by rw [eo,hs]))
  rw [← Category.assoc,hr,eo,add_neg_cancel,he] at val
  apply Over.OverMorphism.ext
  exact val

#print axioms inverseUUVPatch
end
end Q484.HeightFull.ActualVectorAtlas
