import Q484.SingleCrystal.ChainPureHalfEventual
import Q484.SingleCrystal.ChainPureHalfJet
import Q484.SingleCrystal.ChainPureHalfRaw
import Q484.SingleCrystal.ChainFinalLetters
import Q484.SingleCrystal.ChainFinalHeights
import Q484.SingleCrystal.ChainDiscThreshold
import Q484.SingleCrystal.ChainVariableCharacterLetters
import Q484.SingleCrystal.ChainVariableChosen
import Q484.SingleCrystal.ChainJetActual
import Q484.SingleCrystal.ChainTowerPlaces
import Q484.SingleCrystal.ChainPowerParameters
import Q484.SingleCrystal.ChainVariableEventual
import Q484.SingleCrystal.ChainVariableTests
import Q484.SingleCrystal.ChainVariableLocal
open Q484.Scales Filter
open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.JointCrystal
open Q484.Smooth Q484.MovingCompare Q484.Arch
open scoped NumberField
open Q484.Local

set_option backward.isDefEq.respectTransparency true
open Q484.Spread Q484.PositiveSection MvPolynomial Matrix
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 8192

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem curvePureHalfPriced [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    {M : Type} [Fintype M] [DecidableEq M] (pt : Unit → E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (hggk : GGKComparison (K := K) A)
    {Ω U₀ : Type} [Field Ω] [Algebra K Ω] [NontriviallyNormedField U₀] [Algebra K U₀]
    [IsAlgClosed U₀] [IsUltrametricDist U₀]
    (expMap : (Fin 2 → U₀) → E.ambientPoints U₀) (v : Unit → Fin 2 → U₀)
    {k : ℕ} {m degree : ℕ → ℕ} {tower : ℕ → IntermediateField K Ω}
    {points : ∀ j, Unit → fieldRows E.total (tower j)}
    {labels : ∀ j, (Fin 2 → ZMod (m j ^ k)) →+ fieldRows E.total (tower j)}
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal] (hpn : ‖(p : U₀)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K U₀)) (bound₀ : ℝ)
    (rows : ∀ a, receivingRows E expMap (v a) C.U C.coord bound₀ k m tower (fun j => points j a) labels)
    (scale : PaperScale m degree) (hk : 0 < k)
    {d : ℕ} {J₀ : Type} (h : Fin d ≃ Q484.Crystal.Col M J₀)
    (params : E.parameters (Fin 2)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (aff : IsAffineOpen C.U) (good : chartGood params)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s)
    (hi : e ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (cap c₀ e₀ r₀ a b₀ m₀ : ℕ) (ε H₀ G H' M₁ : ℝ), 0 < ε ∧ 0 ≤ H₀ ∧ 0 ≤ G ∧ 0 ≤ H' ∧
      0 < b₀ ∧ 1 ≤ M₁ ∧ bound₀ ≤ (p:ℝ)^e₀ ∧
    ∀ (d₀ deg w₀ u₀ C₀ discPow : ℕ) (amp F : ℝ), 0 ≤ amp → 0 ≤ F →
    (k+65)+1 ≤ C₀ → d₀+2 ≤ C₀ →
    ∀ᶠ j : ℕ in atTop,
    let N := m j ^ k
    let R := smoothR (m j)
    let J := m j * ⌈R⌉₊^(k+65)
    let cut := ⌈(m j:ℝ)*R^(d₀+1)⌉₊
    let D := deg * (cut+1)
    let bits := D * (Fintype.card (Unit ⊕ (Option (Fin 2) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cut/2 + 1
    let B := Real.exp (amp*cut)
    let r := 1/R^u₀
    let Q := points j
    let label := labels j
    ∀ [NeZero N] [NumberField (tower j)] [FiniteDimensional K (tower j)]
      {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (hsz : Fintype.card P = ⌈R^31⌉₊^2)
      (discConst : ℝ) (_ : discConst ≤ m j)
      (_ : (finrank ℚ (tower j) : ℝ) + Q484.Division.rootDiscr (tower j) ≤ discConst * (N:ℝ)^discPow)
      (σ : (tower j) →ₐ[K] L) (hinj : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ u, ∀ g : (tower j) ≃ₐ[K] (tower j), g • (N • Q u) = N • Q u)
      (hQ : ∀ u, N • Q u = restrictPoints E.total (fieldPointArrow K (tower j)) (pt u))
      (ix : Unit → Fin d) (emb : Unit → Option (Fin 2) → Fin 2 ↪ Fin d)
      ,
    let rad := fun u x ψ => rowGridRadius C (Q u) label x ψ r M₁ m₀
    ∃ z : Unit → FullGrid (Fin 2) N → ((tower j) →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin 2) × ρ) → ℂ,
      (∀ u, gridDirections (E := E) C params good (Q u) label (emb u) (rad u) (z u)) ∧
      (∀ u x ψ v, (∀ l, ‖v l‖ = 1) → ∀ l, ‖z u x ψ v l‖ ≤ rowHeight C (Q u) label x ψ * 2 ^ 2) ∧
      (∀ u x, chartKeep C (Q u) label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z u x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad u x ψ : ℂ) * v (ix u)) ∧
      (∀ u x, chartKeep C (Q u) label x → ∀ (ψ : (tower j) →+* ℂ) (v : Fin d → ℂ) j₁ l w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock (Q u) label x j₁) (C.coord l)
          (fun t => (rad u x ψ : ℂ) * v (emb u j₁ t)) w → z u x ψ v (.inr (j₁,l)) = w) ∧
    ∀ {Λ : Type} [Fintype Λ] (mark : Λ → Unit)
        (τ : (tower j) →+* ℂ) (imagRoot : K) (_ : τ (algebraMap K (tower j) imagRoot) = Complex.I)
        {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y]
        (period : (Fin 2 → ℂ) ≃ₗ[ℂ] V) (exp : V →+ Y)
        (ker : ∀ z : Fin 2 → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
        (t : V ≃ₗ[ℂ] (Fin 2 → ℂ)) (u : Unit → V)
        (H : Λ → Option (Fin 2) → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
        (freq : Λ → Option (Fin 2) → Fin 2 → ℤ) (a₀ : Λ → ℤ) (δ : Λ → ℂ)
        (_ : ∀ w j y, H w j (Q484.Readout.periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (freq w j i : ℂ) * y i)
        (_ : ∀ w, H w none (t (u (mark w))) = 2 * Real.pi * Complex.I * a₀ w + δ w)
        (poly : Λ → MvPolynomial (Unit ⊕ (Option (Fin 2) × ρ)) ℂ)
        (_ : ∀ w, (poly w).totalDegree + cut ≤ D)
        {W cost err : ℝ} (_ : 1 ≤ W)
        (_ : ∀ w v, (∀ j, ‖v j‖ = 1) → ‖eval v (poly w)‖ ≤ B)
        (_ : 0 ≤ err)
        (bad : Unit → Finset (FullGrid (Fin 2) N)) {A₀ : ℝ},
        let S := jetIndices d J
        let f := fun w (x : FullGrid (Fin 2) N) (v : Fin d → ℂ) =>
          ∏ l, character period exp (freq w l) (exp (t.symm (gridLog period t (u (mark w)) x l)) +
            exp (t.symm (fun b => (r : ℂ) * v (emb (mark w) l b))))
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin 2) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (freq w) x).val / N))
          (fun _ => fun j => characterDirection (H w) (δ w) (ix (mark w)) (fun l => emb (mark w) l) (Pi.single j 1))
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        (∀ l, ∀ x ∉ bad l, rowHeight C (Q l) label x τ * 2 ^ 2 ≤ W) →
        (∀ l, ∀ x ∉ bad l, chartKeep C (Q l) label x) →
        (∀ w x, x ∉ bad (mark w) → ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z (mark w) x τ v) (poly w) - f w x v‖ ≤ cost * (1 / 2 : ℝ)^cut) →
        (∀ w, 8 * (‖δ w‖ * W) ≤ (cut : ℝ)) →
        (∀ w, 2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin 2) × ρ)) * W ^ D) +
            (cost * Real.exp (‖δ w‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ cut ≤ err) →
        (∀ w x, x ∉ bad (mark w) → ∀ v, (∀ j, ‖v j‖ = 1) → ‖f w x v‖ ≤ A₀) →
        (∀ w y x, ‖shiftedJet S (Equiv.refl _) 1 (b w) y x‖ ≤ A₀) →
    ∀ (fw : complexBallApproximation (tower j)) (hn : ¬p ∣ N),
    (∀ w, ‖δ w‖ ≤ F*cut) →
    ∀ q : ℕ, 3*(2*c₀)*(q*Fintype.card Unit) ≤ N^2 → q*Fintype.card Unit*3 ≤ ⌊(N:ℝ)^ε⌋₊ →
    let G₀ := Multiplicative (Fin d → ZMod N)
    let order := manyNodeJetOrder J (Multiplicative.toAdd : G₀ ≃ _) Multiplicative.toAdd.bijective
    let src := curvePureSource (N := N) h
    ∃ (letters : Λ → Matrix (JetIndex d J × G₀) (JetIndex d J × G₀) (tower j))
      (U : Λ → Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) (tower j)),
      Nonempty (CurveHalf P N 1 cap (Fintype.card Unit * 3) q (curveSampleEmbed h) (receivingPlaces (tower j) place) (m j) (C₀+132) R letters) ∧
      (∀ w, ∃ coeff, letters w = shiftedJet S order 1 coeff) ∧
      (∀ w y x, (order y).1 = (order x).1 →
        letters w y x = U w (src (mark w) (order y).1,(order y).2) (src (mark w) (order y).1,(order x).2)) ∧
      (∀ w, ∃ coeff, U w = shiftedJet S (Equiv.refl _) 1 coeff) ∧
      ∀ w (g : (tower j) ≃ₐ[K] (tower j)), ∃ M₀ E₀ : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) ℂ,
        (U w).map (τ.comp g.toRingEquiv.toRingHom) =
          shiftedJet S (Equiv.refl _) 1 (fun x => b w (fullGridPerm label hinj ho (Q (mark w)) (hf (mark w)) g x)) + M₀ + E₀ ∧
          M₀.rank ≤ (bad (mark w)).card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨cap,c₀,e₀,r₀,a,b₀,m₀,ε,H₀,G,H',M₁,hε,hH₀,hG,hH',hb,hM,hB₀,run⟩ :=
    curvePureHalfRaw E e he i C hU count pt hn hdim hggk expMap v p hpn place heq bound₀ rows
      scale hk h params hc bost aff good gen hi hC
  refine ⟨cap,c₀,e₀,r₀,a,b₀,m₀,ε,H₀,G,H',M₁,hε,hH₀,hG,hH',hb,hM,hB₀,?_⟩
  intro d₀ deg w₀ u₀ C₀ discPow amp F hamp hF hC₀ hd₀
  filter_upwards [run,chainDiscThreshold scale.m_top k discPow,
    scale.m_top.eventually (chainFinalHeights k p e₀ r₀ (Fintype.card Unit) H' H₀ G hH' hH₀ hG),
    scale.m_top.eventually (chainFinalLetters (k+65) deg (Fintype.card (Unit ⊕ (Option (Fin 2) × ρ)))
      w₀ a b₀ 2 m₀ u₀ C₀ d₀ hC₀ hd₀ hM hamp hF),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj hdisc hht hfin hr₀
  intro N R J cut D bits B r Q label _ _ _ P _ _ _ hsz discConst hcst hd σ hinj ho hf hQ ix emb rad
  change 1 ≤ R at hr₀
  have hr : 0 < r := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le hr₀) _)
  have hr' : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hr₀)
  obtain ⟨z,hz,hbnd,htime,hsec,make⟩ := hj (P:=P) σ hinj ho hf hQ ix emb r hr hr'
  refine ⟨z,hz,hbnd,htime,hsec,?_⟩
  intro Λ _ mark τ imagRoot himag V Y _ _ _ period exp ker t u H freq a₀ δ hform hu poly hdeg
  intro W cost err hW hpoly herr bad A₀ S f b hr₁ hw₁ hk₁ happ hδ hsmall hf₁ hb₁
  intro fw hpN hδ₀
  obtain ⟨hF₁,hA,he₀,hX,hcost,hM₁⟩ := hht _ hsz
  obtain ⟨hprice,B₀,hb₀,h₁,h₂,h₃⟩ := hfin _ _ (F*cut) ((r₀:ℝ)*Real.log N)
    (ballThreshold (tower j)) hsz hM₁ (by positivity) le_rfl hX (hdisc _ discConst hcst hd)
  exact make J mark τ imagRoot himag period exp ker t u H freq a₀ δ hform hu poly cut bits D hdeg
    (Real.exp_pos (amp*cut)).le hW hpoly herr bad hr₁ hw₁ hk₁ happ hδ hsmall hf₁ hb₁
    fw hsz hpN (F*cut) (R^132) (R^132) hδ₀ hF₁ hA he₀ hX hcost B₀ (m j) (C₀+132)
    hprice hb₀ h₁ h₂ h₃

#print axioms curvePureHalfPriced
end Q484.JointCrystal
