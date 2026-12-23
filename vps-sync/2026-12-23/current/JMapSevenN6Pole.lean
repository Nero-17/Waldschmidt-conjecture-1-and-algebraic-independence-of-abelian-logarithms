import JMapSevenN6ActualFixedChart
import JMapSevenN6RestrictedCharacterGrowth
import JMapSevenN6SectionClosedImmersion
import Q484.Projection.TorsorSection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart N6Power Q484.Local
noncomputable section
open scoped Classical TensorProduct
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

open scoped CategoryTheory.MonObj
open Q484.PositiveSection Q484.Arch Q484.Readout Q484.TangentBase Q484.Spread Q484.PackSeven
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology

section
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))

def N6PoleEstimate (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ)
    {I Z : Type} [Fintype I] [Fintype Z]
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (D : A.variety.left.Opens) (le : D ≤ e ⁻¹ᵁ U K i)
    (G : Z → Γ(A.variety.left,D)) : Prop :=
  ∃ (s : ∀ j, (e ⁻¹ᵁ U K j).toScheme ⟶ E.total.left)
    (hs : ∀ j, s j ≫ E.projection.left = (e ⁻¹ᵁ U K j).ι)
    (hbase : ∀ j, ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,e ⁻¹ᵁ U K j))))
    (ρ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] Γ(A.variety.left,D)),
    (∀ v, ρ v = A.variety.left.presheaf.map (homOfLE le).op v) ∧
    (∀ (j : I) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (φ : X → (Γ(A.variety.left,e ⁻¹ᵁ U K j) →ₐ[K] ℂ)),
      (∀ v, Continuous (fun x => φ x v)) →
      ∃ (J : Type) (_ : Fintype J) (T : J → Set X) (l : J → Fin n → X → ℂ),
        (∀ a, IsCompact (T a)) ∧ (∀ x, ∃ a, x ∈ T a) ∧
        (∀ a k, ContinuousOn (l a k) (T a)) ∧
        (∀ a x, x ∈ T a → exp (P (fun k => l a k x)) =
          E.chartLiftPoint ((affine_U K j).preimage e) (hbase j) (s j) (hs j) (φ x)) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ a k x, x ∈ T a → ‖l a k x‖ ≤ B) ∧
    let f := fun (m : Fin n → ℤ) (φ : Γ(A.variety.left,D) →ₐ[K] ℂ) => character P exp m
      (E.chartLiftPoint ((affine_U K i).preimage e) (hbase i) (s i) (hs i) (φ.comp ρ))
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame G φ‖ →
      ‖f m φ‖ ≤ Real.exp (B*M*(eta^d)⁻¹) ∧ max 0 (Real.log ‖f m φ‖) ≤ B*M*(eta^d)⁻¹

private theorem logOfBound6 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ Real.exp y) :
    Real.log x ≤ y := by
  rcases hx.eq_or_lt with h0 | hp
  · rw [← h0,Real.log_zero]
    exact hy
  exact (Real.log_le_iff_le_exp hp).mpr h

private theorem poleEstimate6 (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {I Z : Type} [Fintype I] [Fintype Z]
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = A.variety.hom)
    (D : A.variety.left.Opens) (le : D ≤ e ⁻¹ᵁ U K i)
    (G : Z → Γ(A.variety.left,D)) (hG : Function.Surjective (MvPolynomial.aeval (R := K) G)) :
    N6PoleEstimate (E := E) P exp e i D le G := by
  have lifts (j : I) : ∃ s : (e ⁻¹ᵁ U K j).toScheme ⟶ E.total.left,
      s ≫ E.projection.left = (e ⁻¹ᵁ U K j).ι := by
    letI : IsAffine (e ⁻¹ᵁ U K j).toScheme := (affine_U K j).preimage e
    exact affineSection E _
  choose s hs using lifts
  have hbase (j : I) : ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,e ⁻¹ᵁ U K j))) := by
    rw [← Category.assoc]
    exact sectionAlgebra_fromSpec (A := A.variety) _ ((affine_U K j).preimage e)
  let ρ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] Γ(A.variety.left,D) :=
    { (A.variety.left.presheaf.map (homOfLE le).op).hom with
      commutes' := fun a => by
        have eq : ((Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ (e ⁻¹ᵁ U K i) (by simp)) ≫
            A.variety.left.presheaf.map (homOfLE le).op =
            (Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ D (by simp) := by
          rw [Category.assoc, Scheme.Hom.appLE_map]
        exact ConcreteCategory.congr_hom eq a }
  refine ⟨s,hs,hbase,ρ,fun _ => rfl,?_,?_⟩
  · intro j X top compact sep φ hφ
    letI := E.ambientT2Space ℂ
    letI := E.ambientLocallyCompactSpace (L := ℂ)
    let b := fun x => E.chartLiftPoint ((affine_U K j).preimage e) (hbase j) (s j) (hs j) (φ x)
    have hb : Continuous b :=
      (fieldPoint_map_continuous ℂ (E.chartLift ((affine_U K j).preimage e)
        (hbase j) (s j) (hs j))).comp (specFamily_continuous φ hφ)
    obtain ⟨J,fJ,T,l,hT,cov,hl,eq⟩ := hexp.compactLift onto C good P b hb
    exact ⟨J,fJ,T,l,hT,cov,hl,eq,compact_bounds T hT l hl⟩
  obtain ⟨al,_,hb,q,_,hq⟩ := chartPullback A.variety e he i
  have same : al = sectionAlgebra (A := A.variety) (e ⁻¹ᵁ U K i) :=
    chartAlgebra_unique A.variety e i al _ hb (hbase i)
  subst al
  obtain ⟨d,B,hB,hf⟩ := n6RestrictedCharacterGrowth hexp onto C good P ker e i he
    (hbase i) q hq (s i) (hs i) D le ρ (fun _ => rfl) G hG
  refine ⟨d,B,hB,?_⟩
  intro m M eta hM heta hm φ hφ
  have bound := hf m M eta hM heta hm φ hφ
  have hnonneg : 0 ≤ B * M * (eta ^ d)⁻¹ :=
    mul_nonneg (mul_nonneg hB hM) (inv_nonneg.mpr (pow_nonneg heta.le d))
  exact ⟨bound, max_le hnonneg (logOfBound6 (norm_nonneg _) hnonneg bound)⟩
end

theorem n6Pole {K I : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype I]
    (g : ℕ) (A : AbelianVariety K) {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    {n : ℕ} (hexp : complexExponential E exp) (ontoExp : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (dim : topologicalKrullDim A.variety.left = g)
    (L : A.variety.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : A.variety.left, ∃ V : A.variety.left.Opens, x ∈ V ∧ ∃ h : Γ(L,⊤),
      V ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h V ∈
        Submodule.span Γ(A.variety.left,V) (Set.range (fun j => n6SectionValue L (t j) V)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective A.variety
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    letI := abelian_integral A
    ∃ π : A.variety.left ⟶ space (Option (Fin g)) K,
      let j : Option (Fin g) := none
      let W := π ⁻¹ᵁ U K j
      let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
      π ≫ projection _ K = A.variety.hom ∧ IsFinite π ∧ IsDominant π ∧
      IsAffineOpen W ∧ Dense (W : Set A.variety.left) ∧
      ∃ (hw : W = n6SectionStalkOpen L (t i)) (hn : Nonempty W),
      letI := hn
      letI := q.toAlgebra
      ∃ (_ : FaithfulSMul (poly K j) Γ(A.variety.left,W))
        (_ : Module.Finite (poly K j) Γ(A.variety.left,W))
        (m : ℕ) (b : Module.Basis (Fin m) (frac K j) (FractionRing Γ(A.variety.left,W)))
        (w : Fin m → Γ(A.variety.left,W)) (B : Matrix (Fin m) (Fin m) (poly K j))
        (δ : Γ(A.variety.left,W)) (a c : ℕ),
        (∀ l, algebraMap Γ(A.variety.left,W) (FractionRing Γ(A.variety.left,W)) (w l) = b l) ∧
        B.det ≠ 0 ∧ (toFrac K j).mapMatrix B = Algebra.traceMatrix (frac K j) b ∧
        q B.det = δ ∧ δ ≠ 0 ∧ (∀ l k, (B l k).totalDegree ≤ 2*a) ∧
        let D := A.variety.left.basicOpen δ
        let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
        IsAffineOpen D ∧ Dense (D : Set A.variety.left) ∧
        (∃ (E : Over (Spec (.of K))) (d : E ⟶ A.variety),
          EffectiveCartierImmersion d.left ∧ Set.range d.left = (D : Set A.variety.left)ᶜ ∧
          ∀ y : Γ(A.variety.left,W), d.left.app W y = 0 ↔ δ ∣ y) ∧
        (∀ r : K, ρ (q (MvPolynomial.C r)) = algebraMap K Γ(A.variety.left,D) r) ∧
        ∃ u : Γ(A.variety.left,D), ρ δ * u = 1 ∧
          let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
            (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
          Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
          (∃ (e : A.variety.left ⟶ space I K) (closed : IsClosedImmersion e),
            letI := closed
            e ≫ projection I K = A.variety.hom ∧
            (∀ k, e ⁻¹ᵁ U K k = n6SectionStalkOpen L (t k)) ∧
            (∀ x : A.variety.left, ∃ k, x ∈ e ⁻¹ᵁ U K k) ∧
            e ⁻¹ᵁ U K i = W ∧
            ∃ le : D ≤ e ⁻¹ᵁ U K i, N6PoleEstimate (E := E) P exp e i D le G) ∧
          SectionBounds K (fun l => n6SectionRatioRes L t i l hw.le)
            (fun k => q (MvPolynomial.X k)) w δ ∧
          (∀ (M : ℕ) (s : Γ(tensorPower L M,⊤)),
            let x := n6SectionQuotient L (t i) M W hw.le
              (n6SectionValue (tensorPower L M) s W)
            ∃ C : Fin m → poly K j,
              (∑ l, q (C l) * w l) = δ * x ∧
              MvPolynomial.aeval G (n6DeltaPolynomial C 0) = ρ x ∧
              (n6DeltaPolynomial C 0).totalDegree ≤ M + c) ∧
          ∀ σ : K →+* ℂ,
            letI := σ.toAlgebra
            let p := pullback.fst A.variety.hom (fieldSpecMap K ℂ)
            let V := p ⁻¹ᵁ D
            letI : Algebra ℂ Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V) :=
              sectionAlgebra (A := ambientBase A.variety ℂ) V
            Flat p ∧ IsAffineOpen V ∧ Dense (p ⁻¹' (D : Set A.variety.left)) ∧
            Nonempty (V.toScheme ≅ Spec (.of (ℂ ⊗[K] Γ(A.variety.left,D)))) ∧
            Function.Surjective (MvPolynomial.aeval (R := ℂ)
              (fun k => (p.app D (G k) :
                Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V)))) := by
  letI := abelian_integral A
  letI := A.noetherian_space
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,data⟩ :=
    n6ActualFixedChart g A dim L t gen aff surj i hi
  let j : Option (Fin g) := none
  let W := π ⁻¹ᵁ U K j
  let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  letI : Nonempty W := hn
  letI := q.toAlgebra
  obtain ⟨faith,fin,m,b,w,B,δ,a,c,hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,bounds,expand,complex⟩ := data
  let D := A.variety.left.basicOpen δ
  let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
  let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
    (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,?_,bounds,expand,complex⟩
  obtain ⟨e,closed,he,charts⟩ := n6SectionClosedImmersion A.variety.hom L t gen aff surj
  letI : IsClosedImmersion e := closed
  have matchW : e ⁻¹ᵁ U K i = W := (charts i).choose.trans hw.symm
  have le : D ≤ e ⁻¹ᵁ U K i := (A.variety.left.basicOpen_le δ).trans matchW.ge
  refine ⟨e,closed,he,fun k => (charts k).choose,?_,matchW,le,?_⟩
  · intro x
    obtain ⟨k,hk⟩ := (n6SectionGeneratingCover L t gen).2 x
    exact ⟨k,by rw [(charts k).choose]; exact hk⟩
  exact poleEstimate6 (E := E) P hexp ontoExp C good ker e i he D le G onto

#print axioms n6Pole
end
end Q484.Projection
