import JMapSevenN6Chart
import JMapSevenN6ActualFixedChart
import Q484.PositiveSection.Fixed
import Q484.PositiveSection.FWPolynomial
import Q484.Geometry.PeriodParameters
import Q484.Geometry.OrbitDense
import Q484.Projection.Embedding
import Q484.Projection.TotalAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Filter
namespace Q484.Projection
open ProjectiveChart Q484.Local Q484.PositiveSection Q484.Arch Q484.Readout
  Q484.TangentBase Q484.Spread
noncomputable section
open scoped CategoryTheory.MonObj Classical TensorProduct
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

variable {K I H J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- The affine frame omits the pivot. The original trace estimate includes it. -/
private theorem n6DenseBounds {B : Type} [CommRing B] [Algebra K B]
    (i : I) (z : I → B) (p : H → B) (w : J → B) (δ : B)
    (hb : SectionBounds K z p w δ) :
    SectionBounds K (fun l : {l : I // l ≠ i} => z l.val) p w δ := by
  intro alg
  obtain ⟨D,d,P,Q,hP,hQ,h⟩ := @hb alg
  refine ⟨D,d,P,Q,hP,hQ,?_⟩
  intro A fin M s c R hR hs
  apply h A M s c R hR
  intro φ
  have sub : ∑ l : {l : I // l ≠ i}, ‖φ (z l.val)‖ ^ 2 ≤ ∑ l, ‖φ (z l)‖ ^ 2 := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun l : I => l ≠ i)
      (fun l => ‖φ (z l)‖ ^ 2)
    rw [← eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf : ‖frame z φ‖ ≤ ‖frame (fun l : {l : I // l ≠ i} => z l.val) φ‖ := by
    unfold frame
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (add_le_add le_rfl sub))
  have hφ := hs φ
  rw [norm_mul,norm_pow] at hφ ⊢
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf M)
    (norm_nonneg _)).trans hφ

/-- The quantifiers are those of Fan–Wan, p.84, (19.3), with the same
trace generators and the same inverse discriminant at every frequency. -/
def N6DenseEstimate {B : Type} [CommRing B] [Algebra K B] [Algebra K ℂ]
    {Z : Type} [Fintype Z] (g : ℕ) (z : Z → B) (p : H → B) (w : J → B)
    (δ : B) {n : ℕ} (f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ) : Prop :=
  ∃ (D d : ℕ) (P Q : ℝ), 0 ≤ P ∧ 1 ≤ Q ∧
    ∃ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
    let eta := (R j ^ b)⁻¹
    let U := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    ∃ a : MvPolynomial (H ⊕ J ⊕ Unit) ℂ,
      a.totalDegree ≤ D + d * (M j + 1) + 1 + 1 ∧
      (∀ x, (∀ i, ‖x i‖ = 1) → ‖MvPolynomial.eval x a‖ ≤ P * (U * (1 + eta⁻¹) * Q^(M j))) ∧
      (∀ k, ‖a.coeff k‖ ≤ P * (U * (1 + eta⁻¹) * Q^(M j))) ∧
      ∀ φ : B →ₐ[K] ℂ, φ δ ≠ 0 → 4 * eta ≤ ‖frame z φ‖ →
        ‖MvPolynomial.eval (Sum.elim (fun i => φ (p i))
          (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))) a - f m φ‖ ≤
          U * eta⁻¹ * (1/2 : ℝ)^(M j)

variable (A : AbelianVariety K)

private theorem n6DenseSupports [Algebra K ℂ] (W D : A.variety.left.Opens)
    (le : D ≤ W) (hd : Dense ((pullback.fst A.variety.hom (fieldSpecMap K ℂ)) ⁻¹'
      (D : Set A.variety.left))) :
    Dense (((pullback.fst A.variety.hom (fieldSpecMap K ℂ)) ⁻¹' (D : Set A.variety.left)) ∩
      Set.range (pointSupport (ambientBase A.variety ℂ))) ∧
    Nonempty (Γ(A.variety.left,W) →ₐ[K] ℂ) := by
  let Y := ambientBase A.variety ℂ
  let p := pullback.fst A.variety.hom (fieldSpecMap K ℂ)
  haveI : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap K ℂ))
    infer_instance
  haveI : Nonempty ↥(pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}) :=
    ⟨pointSupport Y (baseOrigin ℂ A.origin)⟩
  have dense : Dense ((p ⁻¹' (D : Set A.variety.left)) ∩ Set.range (pointSupport Y)) :=
    hd.inter_of_isOpen_left (denseRange_pointSupport Y) (D.isOpen.preimage p.continuous)
  refine ⟨dense,?_⟩
  obtain ⟨x,hx,y,hy⟩ := dense.nonempty
  have h : pointSupport Y y ∈ p ⁻¹' (D : Set A.variety.left) := hy.symm ▸ hx
  have hD : p (pointSupport Y y) ∈ D := h
  exact ⟨ambientEval (A := A.variety) W (ambientForgetPoint (A := A.variety) y) (le hD)⟩

/-- The closed embedding is the one given by the original generating sections.
Restriction along the equality of opens transports the chosen trace coordinates. -/
def N6DenseAtlas (i : I) (W : A.variety.left.Opens)
    (p : H → Γ(A.variety.left,W)) (w : J → Γ(A.variety.left,W)) (δ : Γ(A.variety.left,W))
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (eq : e ⁻¹ᵁ U K i = W) : Prop :=
  let V := e ⁻¹ᵁ U K i
  let hv := (affine_U K i).preimage e
  let res := A.variety.left.presheaf.map (homOfLE eq.le).op
  ∃ (q : poly K i →ₐ[K] Γ(A.variety.left,V))
    (base : hv.isoSpec.inv ≫ V.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,V)))),
    Function.Surjective q ∧ (∀ a, q a = e.app (U K i) (chartEquiv K i a)) ∧
    SectionBounds K (fun l => q (MvPolynomial.X l)) (fun l => res (p l))
      (fun l => res (w l)) (res δ) ∧
    ∀ E : VectorExtension A, ∃ (s : V.toScheme ⟶ E.total.left)
      (hs : s ≫ E.projection.left = V.ι),
    ∀ [Algebra K ℂ] (n : ℕ)
      (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
      (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
      complexExponential E exp → Function.Surjective exp →
      (∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      let f := fun (m : Fin n → ℤ) φ => character P exp m (E.chartLiftPoint hv base s hs φ)
      let z := fun l => q (MvPolynomial.X l)
      let g := Module.finrank K (lieSpace A.variety A.origin)
      (∀ m, regularAnalytic (f m)) ∧ growth19 z f ∧
      (fanWan84 A e i q → section19 g z f ∧
        N6DenseEstimate g z (fun l => res (p l)) (fun l => res (w l)) (res δ) f)

private theorem n6DenseOnChart (i : I) (W : A.variety.left.Opens)
    (p : H → Γ(A.variety.left,W)) (w : J → Γ(A.variety.left,W)) (δ : Γ(A.variety.left,W))
    (z : I → Γ(A.variety.left,W)) (bounds : SectionBounds K z p w δ)
    (pt : ∀ [Algebra K ℂ], Nonempty (Γ(A.variety.left,W) →ₐ[K] ℂ))
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (eq : e ⁻¹ᵁ U K i = W)
    (hz : ∀ k, e.appLE (U K i) W eq.ge (sectionEquiv K i (ratio K i k)) = z k) :
    N6DenseAtlas A i W p w δ e eq := by
  subst W
  simp only [Scheme.Hom.appLE_eq_app] at hz
  obtain ⟨alg,_,base,q,sur,hq⟩ := chartPullback A.variety e he i
  have al := @eq_sectionAlgebra K _ A.variety _ ((affine_U K i).preimage e) alg base
  subst alg
  have coords : (fun l => q (MvPolynomial.X l)) =
      (fun l : {l : I // l ≠ i} => z l.val) := by
    funext l
    rw [hq,chartEquiv_X,hz]
  have sub : SectionBounds K (fun l => q (MvPolynomial.X l)) p w δ := by
    rw [coords]
    exact n6DenseBounds i z p w δ bounds
  unfold N6DenseAtlas
  intro V hv res
  have rid (b : Γ(A.variety.left,V)) : res b = b := by
    change A.variety.left.presheaf.map (𝟙 (Opposite.op V)) b = b
    exact ConcreteCategory.congr_hom (A.variety.left.presheaf.map_id (Opposite.op V)) b
  have subres : SectionBounds K (fun l => q (MvPolynomial.X l)) (fun l => res (p l))
      (fun l => res (w l)) (res δ) := by
    have ep : (fun l => res (p l)) = p := funext fun l => rid (p l)
    have ew : (fun l => res (w l)) = w := funext fun l => rid (w l)
    rw [ep,ew,rid δ]
    intro algB
    exact @sub algB
  refine ⟨q,base,sur,hq,subres,?_⟩
  intro E
  haveI : IsAffine (e ⁻¹ᵁ U K i).toScheme := (affine_U K i).preimage e
  obtain ⟨s,hs⟩ := affineSection E (e ⁻¹ᵁ U K i).ι
  refine ⟨s,hs,?_⟩
  intro algC n exp P hexp onto ker f coord g
  obtain ⟨C,good⟩ := periodParameters E P
  have analytic (m) : regularAnalytic (f m) := by
    intro k a ha
    exact local_section_character_analytic hexp onto C good P ker
      (E.chartLift ((affine_U K i).preimage e) base s hs) a ha m
  have growth : growth19 coord f :=
    affine_section_growth hexp onto C good P ker e i he base q hq s hs
  refine ⟨analytic,growth,?_⟩
  intro fw
  have result : section19 g coord f := fw he base hq (@pt algC) n f analytic growth
  obtain ⟨D,d,R,Q,h⟩ := @subres algC
  exact ⟨result,D,d,R,Q,h.1,h.2.1,result.polynomial h⟩

private theorem n6DenseGenerators {W : A.variety.left.Opens}
    (p : H → Γ(A.variety.left,W)) (w : J → Γ(A.variety.left,W)) (δ : Γ(A.variety.left,W))
    (u : Γ(A.variety.left,A.variety.left.basicOpen δ)) :
    let D := A.variety.left.basicOpen δ
    let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
    let G := Sum.elim (fun k => ρ (p k)) (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
    ρ δ * u = 1 →
    ∀ [Algebra K ℂ] (ψ : Γ(A.variety.left,D) →ₐ[K] ℂ),
      ∃ φ : Γ(A.variety.left,W) →ₐ[K] ℂ, (∀ b, φ b = ψ (ρ b)) ∧ φ δ ≠ 0 ∧
        (fun l => ψ (G l)) = Sum.elim (fun k => φ (p k))
          (Sum.elim (fun l => φ (w l)) (fun _ : Unit => (φ δ)⁻¹)) := by
  intro D ρ G hu alg ψ
  have scalar : ((Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ W (by simp)) ≫
      A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ D (by simp) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  let a : Γ(A.variety.left,W) →ₐ[K] Γ(A.variety.left,D) :=
    { ρ with commutes' := fun b => ConcreteCategory.congr_hom scalar b }
  let φ := ψ.comp a
  have inv : φ δ * ψ u = 1 := by
    change ψ (ρ δ) * ψ u = 1
    rw [← map_mul,hu,map_one]
  refine ⟨φ,fun _ => rfl,left_ne_zero_of_mul_eq_one inv,?_⟩
  funext l
  rcases l with k|l|v
  · rfl
  · rfl
  · change ψ u = (φ δ)⁻¹
    exact (inv_eq_of_mul_eq_one_right inv).symm

theorem n6Dense [CharZero K] (g : ℕ) (dim : topologicalKrullDim A.variety.left = g)
    (L : A.variety.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : A.variety.left, ∃ V : A.variety.left.Opens, x ∈ V ∧ ∃ h : Γ(L,⊤),
      V ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h V ∈
        Submodule.span Γ(A.variety.left,V) (Set.range (fun j => n6SectionValue L (t j) V)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective A.variety
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    ∃ π : A.variety.left ⟶ space (Option (Fin g)) K,
      let j : Option (Fin g) := none
      let W := π ⁻¹ᵁ U K j
      let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
      let p := fun k => q (MvPolynomial.X k)
      π ≫ projection _ K = A.variety.hom ∧ IsFinite π ∧ IsDominant π ∧
      IsAffineOpen W ∧ Dense (W : Set A.variety.left) ∧
      ∃ (hw : W = n6SectionStalkOpen L (t i)) (hn : Nonempty W),
        letI := q.toAlgebra
        FaithfulSMul (poly K j) Γ(A.variety.left,W) ∧
        Module.Finite (poly K j) Γ(A.variety.left,W) ∧
        ∃ (m : ℕ) (w : Fin m → Γ(A.variety.left,W)) (B : Matrix (Fin m) (Fin m) (poly K j))
          (δ : Γ(A.variety.left,W)), B.det ≠ 0 ∧ q B.det = δ ∧ δ ≠ 0 ∧
        let D := A.variety.left.basicOpen δ
        let ρ := (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op).hom
        IsAffineOpen D ∧ Dense (D : Set A.variety.left) ∧
        (∃ (Y : Over (Spec (.of K))) (d : Y ⟶ A.variety),
          EffectiveCartierImmersion d.left ∧ Set.range d.left = (D : Set A.variety.left)ᶜ ∧
          ∀ y : Γ(A.variety.left,W), d.left.app W y = 0 ↔ δ ∣ y) ∧
        ∃ u : Γ(A.variety.left,D), ρ δ * u = 1 ∧
          let G := Sum.elim (fun k => ρ (p k)) (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
          Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
          SectionBounds K (fun l => n6SectionRatioRes L t i l hw.le) p w δ ∧
          (∀ [Algebra K ℂ] (ψ : Γ(A.variety.left,D) →ₐ[K] ℂ),
            ∃ φ : Γ(A.variety.left,W) →ₐ[K] ℂ, (∀ b, φ b = ψ (ρ b)) ∧ φ δ ≠ 0 ∧
              (fun l => ψ (G l)) = Sum.elim (fun k => φ (p k))
                (Sum.elim (fun l => φ (w l)) (fun _ : Unit => (φ δ)⁻¹))) ∧
          (∀ σ : K →+* ℂ,
            letI := σ.toAlgebra
            let a := pullback.fst A.variety.hom (fieldSpecMap K ℂ)
            let V := a ⁻¹ᵁ D
            letI : Algebra ℂ Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V) :=
              sectionAlgebra (A := ambientBase A.variety ℂ) V
            Flat a ∧ IsAffineOpen V ∧ Dense ((a ⁻¹' (D : Set A.variety.left)) ∩
              Set.range (pointSupport (ambientBase A.variety ℂ))) ∧
            Function.Surjective (MvPolynomial.aeval (R := ℂ)
              (fun k => (a.app D (G k) :
                Γ((pullback A.variety.hom (fieldSpecMap K ℂ) : Scheme.{0}),V))))) ∧
          ∃ (e : A.variety.left ⟶ space I K) (_ : IsClosedImmersion e)
            (eq : e ⁻¹ᵁ U K i = W), e ≫ projection I K = A.variety.hom ∧
            (∀ k, e.appLE (U K i) W eq.ge (sectionEquiv K i (ratio K i k)) =
              n6SectionRatioRes L t i k hw.le) ∧ N6DenseAtlas A i W p w δ e eq := by
  letI := abelian_integral A
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,data⟩ :=
    n6ActualFixedChart g A dim L t gen aff surj i hi
  let j : Option (Fin g) := none
  let W := π ⁻¹ᵁ U K j
  let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  let p := fun k => q (MvPolynomial.X k)
  letI : Nonempty W := hn
  letI := q.toAlgebra
  obtain ⟨faith,fin,m,b,w,B,δ,a,c,_,hdet,_,hδ,nz,_,hD,denseD,cartier,_,u,hu,onto,bounds,_,complex⟩ :=
    data
  let D := A.variety.left.basicOpen δ
  have le : D ≤ W := A.variety.left.basicOpen_le δ
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,w,B,δ,hdet,hδ,nz,hD,denseD,cartier,u,hu,onto,
    bounds,n6DenseGenerators A p w δ u hu,?_,?_⟩
  · intro σ
    letI := σ.toAlgebra
    obtain ⟨flat,affV,denseV,_,genV⟩ := complex σ
    exact ⟨flat,affV,(n6DenseSupports A W D le denseV).1,genV⟩
  · obtain ⟨e,closed,he,charts⟩ := n6SectionClosedImmersion A.variety.hom L t gen aff surj
    letI : IsClosedImmersion e := closed
    obtain ⟨hd,ratioEq⟩ := charts i
    have eq : e ⁻¹ᵁ U K i = W := hd.trans hw.symm
    have hz (k : I) : e.appLE (U K i) W eq.ge (sectionEquiv K i (ratio K i k)) =
        n6SectionRatioRes L t i k hw.le := by
      unfold n6SectionRatioRes
      rw [← ratioEq k]
      exact (ConcreteCategory.congr_hom (e.appLE_map hd.ge (homOfLE hw.le).op)
        (sectionEquiv K i (ratio K i k))).symm
    have pt : ∀ [Algebra K ℂ], Nonempty (Γ(A.variety.left,W) →ₐ[K] ℂ) := by
      let P : Algebra K ℂ → Prop := fun a =>
        letI := a
        Nonempty (Γ(A.variety.left,W) →ₐ[K] ℂ)
      have family (σ : K →+* ℂ) : P σ.toAlgebra := by
        letI := σ.toAlgebra
        exact (n6DenseSupports A W D le (complex σ).2.2.1).2
      intro alg
      have ha : (algebraMap K ℂ).toAlgebra = alg := toAlgebra_algebraMap
      exact (congrArg P ha).mp (family (algebraMap K ℂ))
    exact ⟨e,closed,eq,he,hz,n6DenseOnChart A i W p w δ _ bounds pt e he eq hz⟩

#print axioms n6Dense
end
end Q484.Projection
