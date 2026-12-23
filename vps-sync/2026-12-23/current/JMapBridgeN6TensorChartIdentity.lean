import JMapSevenN6Den
import Q484.PositiveSection.Trace
import Q484.Local.SeparateSections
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

open Q484.PositiveSection

def n6SwapRestrict {K B R : Type} [Field K] [Algebra K ℂ] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] (ρ : B →ₐ[K] R) (s : B ⊗[K] ℂ) : ℂ ⊗[K] R :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) ρ (Algebra.TensorProduct.comm K B ℂ s)

private theorem n6SwapPoint {K B R : Type} [Field K] [Algebra K ℂ] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] (ρ : B →ₐ[K] R) (s : B ⊗[K] ℂ)
    (ev : (ℂ ⊗[K] R) →ₐ[ℂ] ℂ) :
    let ψ : R →ₐ[K] ℂ := (ev.restrictScalars K).comp Algebra.TensorProduct.includeRight
    ev (n6SwapRestrict ρ s) = Q484.PositiveSection.chartEval (ψ.comp ρ) s := by
  intro ψ
  induction s using TensorProduct.induction_on with
  | zero => simp [n6SwapRestrict]
  | add s t h k => simp only [n6SwapRestrict,map_add] at *; rw [h,k]
  | tmul b c =>
    have eq : c ⊗ₜ[K] ρ b = algebraMap ℂ (ℂ ⊗[K] R) c * ((1:ℂ) ⊗ₜ[K] ρ b) := by
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    change ev (c ⊗ₜ[K] ρ b) = _
    rw [eq,map_mul,ev.commutes]
    change c * ψ (ρ b) = _
    rw [mul_comm]
    simp [Q484.PositiveSection.chartEval]

def N6TensorEstimate {K B R I J T : Type} [Field K] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] [Fintype I] (z : I → B) (ρ : B →ₐ[K] R)
    (G : J ⊕ T ⊕ Unit → R) : Prop :=
  ∀ σ : K →+* ℂ,
    letI := σ.toAlgebra
    ∀ [_root_.IsReduced (ℂ ⊗[K] R)], ∃ (D d : ℕ) (P Q : ℝ), 0 ≤ P ∧ 1 ≤ Q ∧
      ∀ (M : ℕ) (s : B ⊗[K] ℂ) (H : ℝ), 0 ≤ H →
      (∀ φ : B →ₐ[K] ℂ, ‖Q484.PositiveSection.chartEval φ s * frame z φ ^ M‖ ≤ H) →
      ∃ p : MvPolynomial (J ⊕ T ⊕ Unit) ℂ,
        p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
        (∀ t, (∀ i, ‖t i‖ = 1) → ‖MvPolynomial.eval t p‖ ≤ P * (H * Q^M)) ∧
        (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
        MvPolynomial.aeval (R := ℂ) (fun k => (1:ℂ) ⊗ₜ[K] G k) p = n6SwapRestrict ρ s

private theorem n6TensorBound {K B R I J T : Type} [Field K] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K R] [Fintype I] [Finite J] [Finite T]
    (z : I → B) (t : J → B) (w : T → B) (δ : B) (ρ : B →ₐ[K] R)
    (u : R) (hu : ρ δ * u = 1) (bounds : SectionBounds K z t w δ) :
    let G := Sum.elim (fun k => ρ (t k)) (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
    Function.Surjective (MvPolynomial.aeval (R := K) G) → N6TensorEstimate z ρ G := by
  intro G onto
  unfold N6TensorEstimate
  intro σ
  letI := σ.toAlgebra
  intro hred
  letI : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective _ onto
  unfold SectionBounds at bounds
  obtain ⟨D,d,P,Q,hb⟩ := @bounds σ.toAlgebra
  refine ⟨D,d,P,Q,hb.1,hb.2.1,?_⟩
  intro M s H hH hs
  obtain ⟨p,deg,circ,coeff,point⟩ := estimate_tensor_chart hb M s H hH hs
  refine ⟨p,deg,circ,coeff,?_⟩
  apply Q484.Local.separateSections (K := ℂ)
  intro ev
  let ψ : R →ₐ[K] ℂ := (ev.restrictScalars K).comp Algebra.TensorProduct.includeRight
  let φ := ψ.comp ρ
  have inv : φ δ * ψ u = 1 := (map_mul ψ (ρ δ) u).symm.trans
    ((congrArg ψ hu).trans (map_one ψ))
  have ne : φ δ ≠ 0 := left_ne_zero_of_mul_eq_one inv
  let args := Sum.elim (fun k => φ (t k)) (Sum.elim (fun l => φ (w l)) (fun _ : Unit => (φ δ)⁻¹))
  have hom : ev.comp (MvPolynomial.aeval (R := ℂ) (fun k => (1:ℂ) ⊗ₜ[K] G k)) =
      MvPolynomial.aeval (R := ℂ) args := by
    ext k
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    change ψ (G k) = args k
    rcases k with k | (l | v)
    · rfl
    · rfl
    · exact (inv_eq_of_mul_eq_one_right inv).symm
  exact (DFunLike.congr_fun hom p).trans ((point φ ne).trans (n6SwapPoint ρ s ev).symm)

def n6ChartRestriction {K : Type} [Field K] (Y : Over (Spec (.of K)))
    {V D : Y.left.Opens} (h : D ≤ V) : Γ(Y.left,V) →ₐ[K] Γ(Y.left,D) where
  toRingHom := (Y.left.presheaf.map (homOfLE h).op).hom
  commutes' a := by
    have compat : ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ V (by simp)) ≫
        Y.left.presheaf.map (homOfLE h).op =
        (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ D (by simp) := by
      rw [Category.assoc, Scheme.Hom.appLE_map]
    exact ConcreteCategory.congr_hom compat a

/- N6Trace 在 n6Den 返回图之后、选择 M 与截面之前调用 n6TensorChartIdentity。
   N6TensorEstimate 的 s 须由原解析截面的代数化提供，H、hH 和逐点 frame 界由
   N6Mean 回填；复基变的 IsReduced 实例须由同图的几何约化性消去。
   n6SwapRestrict 先交换因子，再用这个 D 的限制态射。 -/
theorem n6TensorChartIdentity {K I : Type} [Field K] [CharZero K] [Fintype I]
    (g : ℕ) (A : AbelianVariety K) (dim : topologicalKrullDim A.variety.left = g)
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
          N6DenFamily (X := A.variety.left) (W := W) q w B δ G ∧
          N6TensorEstimate (fun l => n6SectionRatioRes L t i l hw.le)
            (n6ChartRestriction A.variety (A.variety.left.basicOpen_le δ)) G := by
  letI := abelian_integral A
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,den,bounds,_⟩ :=
      n6Den g A dim L t gen aff surj i hi
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cartier,scal,u,hu,onto,den,?_⟩
  let j : Option (Fin g) := none
  let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
  exact n6TensorBound (fun l => n6SectionRatioRes L t i l hw.le)
    (fun k => q (MvPolynomial.X k)) w δ
    (n6ChartRestriction A.variety (A.variety.left.basicOpen_le δ)) u hu bounds onto

#print axioms n6TensorChartIdentity
end
end Q484.Projection
