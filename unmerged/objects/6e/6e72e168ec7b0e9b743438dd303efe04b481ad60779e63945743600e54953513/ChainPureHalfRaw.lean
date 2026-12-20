import Q484.SingleCrystal.ChainPureHalfEventual
import Q484.SingleCrystal.ChainPureHalfJet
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
set_option maxHeartbeats 360000
set_option Elab.async false
set_option maxRecDepth 8192

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem curvePureHalfRaw [Fintype I] {L : Type} [Field L] [CharZero L]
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
    ∀ᶠ j : ℕ in atTop,
    let N := m j ^ k
    let R := smoothR (m j)
    let Q := points j
    let label := labels j
    ∀ [NeZero N] [NumberField (tower j)] [FiniteDimensional K (tower j)]
      {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
      (σ : (tower j) →ₐ[K] L) (hinj : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ u, ∀ g : (tower j) ≃ₐ[K] (tower j), g • (N • Q u) = N • Q u)
      (hQ : ∀ u, N • Q u = restrictPoints E.total (fieldPointArrow K (tower j)) (pt u))
      (ix : Unit → Fin d) (emb : Unit → Option (Fin 2) → Fin 2 ↪ Fin d)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1),
    let rad := fun u x ψ => rowGridRadius C (Q u) label x ψ r M₁ m₀
    ∃ z : Unit → FullGrid (Fin 2) N → ((tower j) →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin 2) × ρ) → ℂ,
      (∀ u, gridDirections (E := E) C params good (Q u) label (emb u) (rad u) (z u)) ∧
      (∀ u x ψ v, (∀ l, ‖v l‖ = 1) → ∀ l, ‖z u x ψ v l‖ ≤ rowHeight C (Q u) label x ψ * 2 ^ 2) ∧
      (∀ u x, chartKeep C (Q u) label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z u x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad u x ψ : ℂ) * v (ix u)) ∧
      (∀ u x, chartKeep C (Q u) label x → ∀ (ψ : (tower j) →+* ℂ) (v : Fin d → ℂ) j₁ l w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock (Q u) label x j₁) (C.coord l)
          (fun t => (rad u x ψ : ℂ) * v (emb u j₁ t)) w → z u x ψ v (.inr (j₁,l)) = w) ∧
    ∀ (J : ℕ) {Λ : Type} [Fintype Λ] (mark : Λ → Unit)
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
        (poly : Λ → MvPolynomial (Unit ⊕ (Option (Fin 2) × ρ)) ℂ) (cut bits D : ℕ)
        (_ : ∀ w, (poly w).totalDegree + cut ≤ D)
        {B W cost err : ℝ} (_ : 0 ≤ B) (_ : 1 ≤ W)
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
    ∀ (fw : complexBallApproximation (tower j)) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
      (hn : ¬p ∣ N) (δ₀ Hf Ha : ℝ), (∀ w, ‖δ w‖ ≤ δ₀) →
    H' * (1 + Real.log N) + Real.log N ≤ Hf → H' * (1 + Real.log N) ≤ Ha →
    let X := (r₀:ℝ)*Real.log N
    (e₀:ℝ)*Real.log p ≤ Hf → X ≤ Ha →
    Fintype.card Unit * (H₀*(1+Real.log N)+3*((Fintype.card P).choose 2:ℝ)*G) ≤ Hf - Real.log N →
    let k₀ := Fintype.card (Unit ⊕ (Option (Fin 2) × ρ))
    let price := letterCost bits D a b₀ J 2 k₀ m₀ B δ₀ r M₁ Hf Ha
    let aMax := (letterArchCost D J bits 2 k₀ m₀ B δ₀ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    ∀ (B₀ m' exponent : ℕ), 0 ≤ price → ballThreshold (tower j) + Fintype.card P * (Fintype.card Unit * price) ≤ B₀ * Real.log 2 →
    aMax ≤ m'*R^(exponent+72) → (B₀:ℝ) ≤ m'*R^(exponent+72) → Fintype.card Unit * (2*price/Real.log 2) ≤ m'*R^(exponent+72) →
    ∀ q : ℕ, 3*(2*c₀)*(q*Fintype.card Unit) ≤ N^2 → q*Fintype.card Unit*3 ≤ ⌊(N:ℝ)^ε⌋₊ →
    let G₀ := Multiplicative (Fin d → ZMod N)
    let order := manyNodeJetOrder J (Multiplicative.toAdd : G₀ ≃ _) Multiplicative.toAdd.bijective
    let src := curvePureSource (N := N) h
    ∃ (letters : Λ → Matrix (JetIndex d J × G₀) (JetIndex d J × G₀) (tower j))
      (U : Λ → Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) (tower j)),
      Nonempty (CurveHalf P N 1 cap (Fintype.card Unit * 3) q (curveSampleEmbed h) (receivingPlaces (tower j) place) m' exponent R letters) ∧
      (∀ w, ∃ coeff, letters w = shiftedJet S order 1 coeff) ∧
      (∀ w y x, (order y).1 = (order x).1 →
        letters w y x = U w (src (mark w) (order y).1,(order y).2) (src (mark w) (order y).1,(order x).2)) ∧
      (∀ w, ∃ coeff, U w = shiftedJet S (Equiv.refl _) 1 coeff) ∧
      ∀ w (g : (tower j) ≃ₐ[K] (tower j)), ∃ M₀ E₀ : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) ℂ,
        (U w).map (τ.comp g.toRingEquiv.toRingHom) =
          shiftedJet S (Equiv.refl _) 1 (fun x => b w (fullGridPerm label hinj ho (Q (mark w)) (hf (mark w)) g x)) + M₀ + E₀ ∧
          M₀.rank ≤ (bad (mark w)).card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨cap,c₀,e₀,r₀,H₀,G,ε,hε,hH₀,hG,hB₀,run⟩ := curvePureHalfEventual (M := M) E e he i C hU count pt hn hdim hggk
    expMap v p hpn place heq bound₀ rows scale hk params hc bost hi hC
  obtain ⟨H',hH',a,b₀,m₀,M₁,hb,hM,build⟩ :=
    curveVariableCharacterLetters C aff params good gen e he i hU.symm pt hggk
  refine ⟨cap,c₀,e₀,r₀,a,b₀,m₀,ε,H₀,G,H',M₁,hε,hH₀,hG,hH',hb,hM,hB₀,?_⟩
  filter_upwards [run] with j hj
  intro N R Q label _ _ _ P _ _ _ σ hinj ho hf hQ ix emb r hr hr' rad
  choose den weight hden hcost hmax hw hcost' hh tail using fun l =>
    build l (Q l) label hinj ho (hf l) (ix l) (emb l) r hr hr' (hQ l)
  choose z hz hbnd htime hsec make using tail
  refine ⟨z,hz,hbnd,htime,hsec,?_⟩
  intro J Λ _ mark τ imagRoot himag V Y _ _ _ period exp ker t u H freq a₀ δ hform hu poly cut bits D hdeg
  intro B W cost err hB hW hpoly herr bad A₀ S f b hr₁ hw₁ hk₁ happ hδ hsmall hf₁ hb₁
  intro fw hsz hpN δ₀ Hf Ha hδ₀ hF hA X he₀ hX hc₀ k₀ price aMax B₀ m' exponent hprice hb₀ h₁ h₂ h₃ q hq₁ hq₂ G₀ order src
  let idx : (↥S × G₀) ≃ (Fin d → ZMod N) × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
  have hS : ∀ l ∈ S, (∑ j, l j) ≤ J := fun l hl => ((mem_jetIndices d J l).mp hl).le
  choose Z U hjet hclear harch hblock hujet decomp using fun w : Λ =>
    make (mark w) J (Λ := Unit) τ imagRoot himag period exp ker t (u (mark w))
      (fun _ => H w) (fun _ => freq w) (fun _ => a₀ w) (fun _ => δ w)
      (fun _ => hform w) (fun _ => hu w) (fun _ => poly w) cut bits D (fun _ => hdeg w)
      hB hW (fun _ => hpoly w) S hS herr idx (fun _ => src (mark w)) (bad (mark w))
      hr₁ (hw₁ _) (hk₁ _) (fun _ => happ w) (fun _ => hδ w) (fun _ => hsmall w)
      (fun _ => hf₁ w) (fun _ => hb₁ w)
  have input := hj (P := P) h σ hinj hQ S mark den weight bits D a b₀ J m₀ hb hr hr' hM hB hden
    (fun l x => (hcost l x).trans hF) hw (fun l x => (hcost' l x).trans hA) hh δ hδ₀
    (fun w => Z w ()) (fun w => hjet w ()) (fun w => hclear w ()) (fun w => harch w ())
    fw hsz hpN (Fintype.card Unit * 3) q le_rfl hmax X hq₁ hq₂ (by rw [show X = (r₀:ℝ)*Real.log N from rfl, Real.exp_nat_mul,Real.exp_log (by exact_mod_cast NeZero.pos N)]; exact le_mul_of_one_le_left (by positivity) (by norm_num)) he₀ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast NeZero.pos N))) hX hc₀ B₀ m' exponent hprice hb₀ h₁ h₂ h₃
  obtain ⟨letters,shift,jet,block⟩ := curvePureHalfJet h mark (fun w => Z w ()) (fun w => U w ())
    input (fun w => hjet w ()) (fun w => hblock w ())
  exact ⟨letters,fun w => U w (),shift,jet,block,fun w => hujet w (),fun w => decomp w ()⟩

#print axioms curvePureHalfRaw
end Q484.JointCrystal
