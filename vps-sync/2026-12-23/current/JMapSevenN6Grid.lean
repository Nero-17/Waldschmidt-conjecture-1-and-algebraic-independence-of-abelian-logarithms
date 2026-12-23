import JMapSevenN6Tube
import JMapSevenN6Dense

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart N6Power Q484.Local
open Q484.ChartFull Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes
noncomputable section
open scoped Classical TensorProduct ENNReal
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

section
variable {d N : ℕ} {G : Type} [Fintype G]

private theorem n6GridCell (hN : 0 < N) (grid : G ≃ (Fin d → Fin N))
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a ε : ℝ)
    (i : G) (hi : i ∈ enlargedRows grid f b a ε) :
    archCubeCell (grid i) ⊆ n6Bad f b a (ε + 1 / (N : ℝ)) := by
  intro x hx
  have cube : x ∈ n6Cube d := by
    unfold n6Cube
    rw [← archCubeCell_cover (d := d) hN]
    exact Set.mem_iUnion.mpr ⟨grid i,hx⟩
  have wide : ε ≤ ε + 1 / (N : ℝ) := le_add_of_nonneg_right (by positivity)
  refine ⟨cube,?_⟩
  rcases ((n6Bad_grid hN grid f b a ε i).mpr hi).2 with ⟨y,t,ht,hy,hf⟩ | ⟨k,hk⟩
  · left
    refine ⟨y,t,ht.trans wide,?_,hf.trans wide⟩
    exact (dist_triangle x _ y).trans
      ((add_le_add (archCubeCell_radius (grid i) x hx) hy).trans_eq (add_comm _ _))
  · right
    obtain ⟨lo,up⟩ := (archCubeCell_mem (grid i) x).mp hx k
    rw [add_div] at up
    refine ⟨k,?_⟩
    rcases hk with h | h
    · exact Or.inl (up.le.trans (add_le_add h le_rfl))
    · exact Or.inr ((sub_le_sub_left wide 1).trans (h.trans lo))

theorem n6GridPacking (hN : 0 < N) (grid : G ≃ (Fin d → Fin N))
    (h pole : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a ε V : ℝ) (hv : 0 ≤ V)
    (vol : n6Volume d (n6Bad h b a (ε + 1 / (N:ℝ)) ∪
      n6Bad pole b a (ε + 1 / (N:ℝ))) ≤ ENNReal.ofReal V) :
    ((enlargedRows grid h b a ε ∪ enlargedRows grid pole b a ε).card : ℝ) /
      (N:ℝ)^d ≤ V := by
  let s := enlargedRows grid h b a ε ∪ enlargedRows grid pole b a ε
  have pack : (s.card : ℝ≥0∞) * (ENNReal.ofReal (1 / (N:ℝ)))^d ≤ ENNReal.ofReal V := by
    refine le_trans ?_ vol
    refine arch_cell_packing _ (fun i => archCubeCell (grid i))
      (fun i => archCubeCell_measurable (grid i))
      (fun i j hij => archCubeCell_disjoint _ _ (grid.injective.ne hij))
      _ (fun i => (archCubeCell_volume (grid i)).ge) s _ ?_
    intro i hi x hx
    rcases Finset.mem_union.mp hi with hh | hp
    · exact Or.inl (n6GridCell hN grid h b a ε i hh hx)
    · exact Or.inr (n6GridCell hN grid pole b a ε i hp hx)
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top pack
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hv,
    div_pow,one_pow,← mul_div_assoc,mul_one] at bound
  exact bound

private theorem n6GridScale (h pole : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (vol : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ R ε : ℝ, 1 ≤ R → ε ≤ (R ^ c)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 → n6Volume d (n6Bad h b a ε ∪ n6Bad pole b a ε) ≤
        ENNReal.ofReal (C * (R ^ B)⁻¹)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (n : ℕ) (R ε : ℝ), 0 < n → 1 ≤ R →
      ε ≤ (R ^ c)⁻¹ → 1 / (n:ℝ) ≤ ε → ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin d → Fin n)),
        ((enlargedRows grid h b a ε ∪ enlargedRows grid pole b a ε).card : ℝ) /
          (n:ℝ)^d ≤ C * (R ^ B)⁻¹ := by
  obtain ⟨c,C,hc,hC,bound⟩ := vol
  refine ⟨c+1,max C ((2:ℝ)^B),by positivity,hC.trans (le_max_left _ _),?_⟩
  intro n R ε hn hR he hm a ha H _ grid
  have pos : 0 < R := zero_lt_one.trans_le hR
  by_cases big : 2 ≤ R
  · have wide : ε + 1 / (n:ℝ) ≤ (R ^ c)⁻¹ := by
      rw [Real.rpow_add_one pos.ne',mul_inv_rev,inv_mul_eq_div] at he
      have h2 := (div_le_div_of_nonneg_left
        (by positivity : 0 ≤ (R ^ c)⁻¹) (by norm_num : (0:ℝ) < 2) big)
      linarith only [hm,he,h2]
    exact (n6GridPacking hn grid h pole b a ε _ (by positivity : 0 ≤ C * (R^B)⁻¹)
      (bound R _ hR wide a ha)).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))
  · have card : Fintype.card H = n^d := by
      rw [Fintype.card_congr grid,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    refine le_trans ((div_le_one (by positivity : (0:ℝ) < (n:ℝ)^d)).mpr ?_) ?_
    · have hcard := (Finset.card_le_univ
        (enlargedRows grid h b a ε ∪ enlargedRows grid pole b a ε)).trans_eq card
      exact_mod_cast hcard
    · rw [← div_eq_mul_inv,one_le_div (by positivity : 0 < R^B)]
      exact (Real.rpow_le_rpow pos.le (le_of_not_ge big) hB).trans (le_max_right _ _)
end

section
open scoped CategoryTheory.MonObj Topology NNReal
def N6MarkedGrid {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K) : Prop :=
  ∀ σ : K →+* ℂ,
    letI := σ.toAlgebra
    ∀ (E : VectorExtension A)
      (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
      complexExponential E exp → Function.Surjective exp →
      ∀ (n g : ℕ) (_t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
        (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
        (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
      (∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) →
      ∀ (b : Fin (g+1) → ℝ) (B : ℝ), 0 ≤ B →
        let h := fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i
        let pole := fun x => projectiveNorm (projectPoint E f (label exp basis comparison x)) none
        ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
          eps ≤ (R ^ c)⁻¹ → 1 / (N:ℝ) ≤ eps → ∀ a : ℝ, |a| ≤ 1 →
          ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin (g+1) → Fin N)),
            ((enlargedRows grid h b a eps ∪ enlargedRows grid pole b a eps).card : ℝ) /
              (N:ℝ)^(g+1) ≤ C * (R ^ B)⁻¹

theorem n6MarkedGridOfTubes {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K)
    (tubes : N6MarkedTubes A e i f) : N6MarkedGrid A e i f := by
  unfold N6MarkedGrid
  intro σ
  letI := σ.toAlgebra
  intro E exp hexp hs n g t basis comparison inc b B hB h pole
  exact n6GridScale h pole b B hB
    (tubes σ E exp hexp hs n g t basis comparison inc b B hB)

private theorem n6FixedChartPair {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) (i : I)
    (f : A.variety.left ⟶ space (Veronese.Coord I) K)
    (he : e ⁻¹ᵁ U K i ≠ ⊥) (hf : f ⁻¹ᵁ U K none ≠ ⊥) :
    N6MarkedTubes A e i f := by
  unfold N6MarkedTubes
  intro σ
  letI := σ.toAlgebra
  intro E exp hexp hs n g t basis comparison inc b B hB h pole
  exact n6TubePair h pole b B
    (n6ContinuousProjective hexp hs t basis comparison inc e i he b B hB)
    (n6ContinuousProjective hexp hs t basis comparison inc f none hf b B hB)
end

def N6GridCut {K : Type} [Field K] (A : AbelianVariety K) {I : Type} [Fintype I] (e : A.variety.left ⟶ space I K) (i : I)
    (W : A.variety.left.Opens) (δ : Γ(A.variety.left,W)) : Prop :=
  let D := A.variety.left.basicOpen δ
  ∃ (f : A.variety.left ⟶ space (Veronese.Coord I) K)
    (E : Over (Spec (.of K))) (d : E ⟶ A.variety),
    IsClosedImmersion e ∧ e ≫ projection _ K = A.variety.hom ∧
    IsClosedImmersion f ∧ f ≫ projection _ K = A.variety.hom ∧
    e ⁻¹ᵁ U K i = W ∧ f ⁻¹ᵁ U K none = D ∧
    EffectiveCartierImmersion d.left ∧ HyperplaneCut f none d.left ∧
    Set.range d.left = (D : Set A.variety.left)ᶜ ∧
    (∀ y : Γ(A.variety.left,W), d.left.app W y = 0 ↔ δ ∣ y) ∧
    N6MarkedTubes A e i f ∧ N6MarkedGrid A e i f

theorem n6GridCutOfTubeCut {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (i : I) (W : A.variety.left.Opens) (δ : Γ(A.variety.left,W))
    (cut : N6TubeCut A I i W δ) :
    ∃ e : A.variety.left ⟶ space I K, N6GridCut A e i W δ := by
  obtain ⟨e,f,E,d,ce,he,cf,hf,eq,op,eff,hcut,rangeD,ideal,tubes⟩ := cut
  exact ⟨e,f,E,d,ce,he,cf,hf,eq,op,eff,hcut,rangeD,ideal,tubes,
    n6MarkedGridOfTubes A e i f tubes⟩

private theorem n6GridCutOnGivenChart {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (W : A.variety.left.Opens) (eq : W = e ⁻¹ᵁ U K i)
    (δ : Γ(A.variety.left,W)) (hn : δ ≠ 0)
    (hd : ((A.variety.left.basicOpen δ) : Set A.variety.left).Nonempty) :
    N6GridCut A e i W δ := by
  subst W
  have onto : Function.Surjective
      (fun p : poly K i => e.app (U K i) (chartEquiv K i p)) :=
    (e.app_surjective (U K i) (affine_U K i)).comp (chartEquiv K i).surjective
  obtain ⟨p,hp⟩ := onto δ
  obtain ⟨_,_,_,f,cf,bf,_,_,df,E,d,eff,cut,rangeD,_,ideal⟩ :=
    n6OriginalCartierIdeal A e he i p δ hp.symm hn
  suffices tubes : N6MarkedTubes A e i (e ≫ f) from
    ⟨e ≫ f,E,d,inferInstance,he,cf,bf,rfl,df,eff,cut,rangeD,ideal,tubes,
      n6MarkedGridOfTubes A e i (e ≫ f) tubes⟩
  obtain ⟨x,hx⟩ := hd
  apply n6FixedChartPair
  · have hw := A.variety.left.basicOpen_le δ hx
    intro h
    rw [h] at hw
    exact False.elim hw
  · rw [df]
    intro h
    change x ∈ A.variety.left.basicOpen δ at hx
    rw [h] at hx
    exact False.elim hx

theorem n6GridTube {K I : Type} [Field K] [CharZero K] [Fintype I]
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
        (∃ e : A.variety.left ⟶ space I K, N6GridCut A e i W δ) ∧
        (∀ r : K, ρ (q (MvPolynomial.C r)) = algebraMap K Γ(A.variety.left,D) r) ∧
        ∃ u : Γ(A.variety.left,D), ρ δ * u = 1 ∧
          let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
            (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
          Function.Surjective (MvPolynomial.aeval (R := K) G) ∧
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
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,cut,rest⟩ :=
      n6Tube g A dim L t gen aff surj i hi
  exact ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,b,w,B,δ,a,c,
    hb,hdet,hB,hδ,nz,deg,hD,denseD,n6GridCutOfTubeCut A i _ δ cut,rest⟩

section
open scoped CategoryTheory.MonObj
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] (A : AbelianVariety K)

theorem n6Grid [CharZero K] (g : ℕ) (dim : topologicalKrullDim A.variety.left = g)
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
              n6SectionRatioRes L t i k hw.le) ∧ N6DenseAtlas A i W p w δ e eq ∧
            N6GridCut A e i W δ := by
  letI := abelian_integral A
  obtain ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,w,B,δ,hdet,hδ,nz,
    hD,denseD,_,u,hu,onto,bounds,eval,complex,e,closed,eq,he,coords,atlas⟩ :=
      n6Dense A g dim L t gen aff surj i hi
  letI : IsClosedImmersion e := closed
  have gridCut := n6GridCutOnGivenChart A e he i _ eq.symm δ nz denseD.nonempty
  refine ⟨π,base,finite,dominant,hW,denseW,hw,hn,faith,fin,m,w,B,δ,hdet,hδ,nz,
    hD,denseD,?_,u,hu,onto,bounds,eval,complex,e,closed,eq,he,coords,atlas,gridCut⟩
  obtain ⟨_,Y,d,_,_,_,_,_,_,eff,_,rangeD,ideal,_⟩ := gridCut
  exact ⟨Y,d,eff,rangeD,ideal⟩
end

#print axioms n6GridPacking
#print axioms n6MarkedGridOfTubes
#print axioms n6GridTube
#print axioms n6Grid
end
end Q484.Projection
