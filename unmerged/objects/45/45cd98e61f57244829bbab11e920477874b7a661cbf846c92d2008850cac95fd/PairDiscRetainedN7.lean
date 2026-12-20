import Q484.JointCrystal.PairDiscCenterN7
import Q484.FourierCut.Polynomial
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.MovingCompare
open Q484.Readout Q484.ReceivingFull
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (hexp : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (der : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (der i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Tensor Q484.Mixed Q484.Smooth Q484.CompareFull Matrix MvPolynomial
set_option maxRecDepth 16384
set_option maxHeartbeats 6500000
open Q484.FourierCut Q484.Tubes Q484.Projection.ProjectiveChart Q484.Main Q484.Scales
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
include hexp hD in
theorem pairDiscRetainedN7 {dim d k m N J₀ bad : ℕ} [NeZero N]
    {β G T : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [NumberField L]
    (τ : L →ₐ[ℚ] ℂ) (ζ : Lˣ) (hζ : τ (ζ : L) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin d ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {Idx : Type} [Fintype Idx] (proj : A.variety.left ⟶ space Idx K) (idx : Idx)
    (hC : (E.projection.left ≫ proj) ⁻¹ᵁ U K idx ≤ C.U)
    (x : G → L) (Y : G → Option (Fin dim) → E.ambientPoints L)

    (ψ : L →ₐ[K] ℂ) (heq : τ.toRingHom = ψ.toRingHom)
    (i : L) (hi : τ i = Complex.I)
    (P Z : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) ℂ) (M bits D : ℕ)
    (hd : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
    {B R W eta H ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ u (z : (Unit ⊕ (Option (Fin dim) × ρ)) → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (P u)‖ ≤ B)
    (hZ : ∀ u (z : (Unit ⊕ (Option (Fin dim) × ρ)) → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (Z u)‖ ≤ R)
    (heta : 0 < eta) (heta' : 4 * eta ≤ 1) (hε : 0 ≤ ε)
    (D₀ : ℝ) (hM : (pairDiscRadiusN7 hexp t proj idx D₀).choose ≤ (M : ℝ))
    (centers : ∀ g : G, g ∉ skipped → ∀ j : Option (Fin dim),
      ∃ w : Fin n → ℂ, ‖w‖ ≤ D₀ ∧ exp (t.symm w) =
        restrictPoints E.total (embeddingArrow ψ) (Y g j))
    (margin : ∀ g : G, g ∉ skipped → ∀ j : Option (Fin dim),
      8 * eta ≤ projectiveNorm (projectPoint E proj
        (restrictPoints E.total (embeddingArrow ψ) (Y g j))) idx)
    
    (f den tail : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    :
    let r := 2 * eta / (M : ℝ)
    let z := fun (g : G) (ξ : Fin d → ℂ) =>
      Sum.elim (fun _ : Unit => ψ (x g) + ξ (h.symm (.inl ())))
        (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
          (restrictPoints E.total (embeddingArrow ψ) (Y g ji.1) +
            exp (t.symm (fun l => ξ (mixedBlock e h ji.1 l)))))
    let a := fun (g : G) (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) L) =>
      letterCoeff q (mixedCoordinates e h C der (x g) (Y g))
    (∀ u : BoundedFrequency d m, ∀ g : G, g ∉ skipped → ∀ (v : Fin d → ℂ), ‖v‖ ≤ r →
      (∀ j, ‖z g v j‖ ≤ W) ∧ 4 * eta ≤ ‖den u g v‖ ∧ ‖tail u g v‖ ≤ H * (2 * eta)^M ∧
      8 * ‖eval (z g v) (Z u)‖ ≤ (M : ℝ) ∧
      eval (z g v) (P u) = (f u g v * den u g v ^ M - tail u g v) / den u g v ^ M ∧
      2 / (2 : ℝ)^bits * (((D : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)) * W^D) +
        (H * Real.exp ‖eval (z g v) (Z u)‖ + 2 * ‖f u g v‖) * (1 / 2 : ℝ)^M ≤ ε) →
    (∀ u : BoundedFrequency d m, ∀ g ∉ skipped, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      f u g v * Complex.exp (eval (z g v) (Z u) -
        ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * v j) =
        ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (label g))) →
    ∃ q : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) L,
      (∀ u, (q u).totalDegree ≤ D ∧
        (∀ e, ∃ l n : ℤ, (2 : L)^bits * (q u).coeff e = (l : L) + (n : L) * i) ∧
        (∀ ψ : L →+* ℂ, (∑ e ∈ (q u).support, ‖ψ ((q u).coeff e)‖) ≤
          ((D : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)) * (B * Real.exp R + 2 / (2 : ℝ)^bits))) ∧
      (∀ (φ : L →+* ℂ) (gen : (Fin d → ℂ) → (Unit ⊕ (Option (Fin dim) × ρ)) → ℂ)
        (Ω : Set (Fin d → ℝ)) (step rad delta bound cost : ℝ) (cut H₀ b price : ℕ)
        (v : Fin d → Fin d → ℂ),
        1 ≤ bound → generatorBalls gen Ω step rad bound →
        (((D : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)) *
          (B * Real.exp R + 2 / (2 : ℝ)^bits)) * bound^D ≤ 2^H₀ →
        0 < step → 0 < rad → 0 < delta → (∀ y ∈ Ω, ∀ j, delta ≤ y j ∧ y j ≤ 1 - delta) →
        0 < cut → 1 ≤ cost → 8 * ((b : ℝ) / rad + 2 * b / step) ≤ cut →
        (2 : ℝ)^H₀ * (cost * (2 * cut))^J₀ * (4 * (cut : ℝ) + 1)^d ≤ 2^price →
        price ≤ b → J₀ + d < b → 2 * Real.pi ≤ cost →
        (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ cost) →
        ∀ u, retainedJets Ω step cut H₀ b J₀ v (conjugatePolynomial φ (q u) gen)) ∧
      ∃ χ : G → G →* Lˣ, (∀ x g, χ x g = ζ ^ (dotProduct (label x) (label g)).val) ∧
      ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (fun g => a g (q u))).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label)
            (fun _ => label.bijective) (fun _ => V) J₀ s u + A + E ∧
        A.rank ≤ bad ∧ ∀ x y, ‖E x y‖ ≤ ε / r^J₀ := by
  intro r z a good phase
  obtain ⟨q,hq,hχ⟩ := pairDiscCenterN7 (k:=k) (β:=β) C hexp t der hD τ ζ hζ label hm V
    skipped budget e h proj idx hC x Y ψ heq i hi P Z M bits D hd hB hW hP hZ heta heta'
    hε D₀ hM centers margin f den tail good phase
  refine ⟨q,hq,?_,hχ⟩
  intro φ gen Ω step rad delta bound cost cut H₀ b price v hw hz hmass hs hr hδ hu
    hl ha hc hcost hp hj hk hv u
  refine polynomial_truncation φ (q u) gen (hq u).1 hw hz ?_ hs hr hδ hu hl ha hc
    hcost hp hj v hk hv
  exact (mul_le_mul_of_nonneg_right ((hq u).2.2 φ)
    (pow_nonneg (zero_le_one.trans hw) D)).trans hmass

end
end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscRetainedN7
