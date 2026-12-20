import Q484.SingleCrystal.ChainFamilyJetPull
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.JointCrystal
open Q484.Main
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem curveVariableCharacterLetters {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
 (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) [IsClosedImmersion f]
    (hf₀ : f ≫ projection Idx K = A.variety.hom) (p₀ : Idx)
    (hbase : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K p₀) = C.U)
    {Marks : Type} [Fintype Marks] (R : Marks → E.points) (hggk : GGKComparison (K := K) A) :
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∀ (mark : Marks) {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) (R mark)),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, maximalRow C Q label x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C c good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      ∀ (J : ℕ),
      ∀ {Y X Λ : Type} [DecidableEq X]
        (τ : L →+* ℂ) (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
        (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
        (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
        (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)

        (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Λ → Option (Fin n) → Fin n → ℤ) (a₀ : Λ → ℤ) (δ : Λ → ℂ)
        (_ : ∀ w j y, H w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m w j i : ℂ) * y i)
        (_ : ∀ w, H w none (t u) = 2 * Real.pi * Complex.I * a₀ w + δ w)
        (P : Λ → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) ℂ) (M bits D : ℕ)
        (_ : ∀ w, (P w).totalDegree + M ≤ D)
        {B W H₀ err : ℝ} (_ : 0 ≤ B) (_ : 1 ≤ W)
        (_ : ∀ w v, (∀ j, ‖v j‖ = 1) → ‖eval v (P w)‖ ≤ B)
        (S : Finset (Fin d → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ X × ↥S) (src : Λ → X → FullGrid (Fin n) N)
        (bad : Finset (FullGrid (Fin n) N)) {A₀ : ℝ},
        let f := fun w (x : FullGrid (Fin n) N) (v : Fin d → ℂ) =>
          ∏ j, character period exp (m w j) (exp (t.symm (gridLog period t u x j)) +
            exp (t.symm (fun l => (r : ℂ) * v (e j l))))
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (H w) (δ w) i (fun j => e j) (Pi.single j 1))
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        (∀ x ∉ bad, rowHeight C Q label x τ * 2 ^ n ≤ W) →
        (∀ x ∉ bad, chartKeep C Q label x) →
        (∀ w x, x ∉ bad → ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z x τ v) (P w) - f w x v‖ ≤ H₀ * (1 / 2 : ℝ)^M) →
        (∀ w, 8 * (‖δ w‖ * W) ≤ (M : ℝ)) →
        (∀ w, 2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ w‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err) →
        (∀ w x, x ∉ bad → ∀ v, (∀ j, ‖v j‖ = 1) → ‖f w x v‖ ≤ A₀) →
        (∀ w y x, ‖shiftedJet S (Equiv.refl _) 1 (b w) y x‖ ≤ A₀) →
        ∃ (letters : Λ → Matrix Y Y L)
          (U : Λ → Matrix (FullGrid (Fin n) N × ↥S) (FullGrid (Fin n) N × ↥S) L),
          (∀ w, ∃ coeff, letters w = shiftedJet S idx 1 coeff) ∧
          (∀ w y x, IdealClears (letterIdeal (I (src w (idx y).1)) bits D a b₀ J) (letters w y x)) ∧
          (∀ w (ψ : L →+* ℂ) y x, ‖ψ (letters w y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ) ^ bits)) *
              ((rowHeight C Q label (src w (idx y).1) ψ * 2 ^ n)^D / rad (src w (idx y).1) ψ ^ J)) ∧
          (∀ w y x, (idx y).1 = (idx x).1 →
            letters w y x = U w (src w (idx y).1,(idx y).2) (src w (idx y).1,(idx x).2)) ∧
          (∀ w, ∃ coeff, U w = shiftedJet S (Equiv.refl _) 1 coeff) ∧
          ∀ w (g : L ≃ₐ[K] L), ∃ M₀ E₀ : Matrix (FullGrid (Fin n) N × ↥S) (FullGrid (Fin n) N × ↥S) ℂ,
            (U w).map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S (Equiv.refl _) 1 (fun x => b w (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  choose H' hH' hg using fun mark => grid_height E f hf₀ p₀ C hbase (R mark) (silvermanHeight_of_ggk hggk) n
  let H := ∑ mark, H' mark
  have hH : 0 ≤ H := Finset.sum_nonneg (fun mark _ => hH' mark)
  obtain ⟨a,b₀,m₀,M₁,hb,hM,run⟩ := heightCharacter C hU c good gen
  refine ⟨H,hH,a,b₀,m₀,M₁,hb,hM,?_⟩
  intro mark L _ _ _ N d _ Q label hi ho hf i e r hr hr' hR
  have hle : H' mark * (1 + Real.log N) ≤ H * (1 + Real.log N) := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := H') (fun m _ => hH' m) (Finset.mem_univ mark))
      (add_nonneg zero_le_one (Real.log_nonneg hn))
  obtain ⟨I,weight,hI,hiCost,hmax,hw,hwcost,height,rest⟩ := run Q label hi ho hf i e r hr hr' (hH' mark) (hg mark L N Q label hR)
  refine ⟨I,weight,hI,fun x => (hiCost x).trans (add_le_add hle le_rfl),hmax,hw,fun x => (hwcost x).trans hle,height,?_⟩
  intro rad
  obtain ⟨z,hz,hbnd,htime,hsec,tail⟩ := rest
  refine ⟨z,hz,hbnd,htime,hsec,?_⟩
  intro J Y X Λ _ τ imagRoot himag V G _ _ _ period exp ker t u H' m a₀ δ hH' hu P M bits D hD B W H₀ err hB hW hP S hS herr idx src bad A₀ f b hr₁ hw₁ hk happ hδ hsmall hf₁ hb₁
  choose U hU using fun w => tail J τ imagRoot himag period exp ker t u (H' w) (m w) (a₀ w) (δ w)
    (hH' w) (hu w) (P w) M bits D (hD w) hB hW (hP w) S hS herr (Equiv.refl _) 1 bad
    hr₁ hw₁ hk (happ w) (hδ w) (hsmall w) (hf₁ w) (hb₁ w)
  obtain ⟨letters,hjet,hclear,harch,heq⟩ := curveFamilyJetPull S idx src U
    (fun w => by obtain ⟨coeff,_,heq,_⟩ := (hU w).1; exact ⟨coeff,heq⟩)
    (fun x => letterIdeal (I x) bits D a b₀ J)
    (fun w x ψ => (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
      (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label x ψ * 2 ^ n)^D / rad x ψ ^ J))
    (fun w => (hU w).2.1) (fun w => (hU w).2.2.1)
  exact ⟨letters,U,hjet,hclear,harch,heq,
    (fun w => by obtain ⟨coeff,_,heq,_⟩ := (hU w).1; exact ⟨coeff,heq⟩),fun w => (hU w).2.2.2⟩

#print axioms curveVariableCharacterLetters
end Q484.JointCrystal
