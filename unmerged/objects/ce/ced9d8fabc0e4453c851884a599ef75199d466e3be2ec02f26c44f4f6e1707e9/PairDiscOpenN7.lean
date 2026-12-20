import Q484.JointCrystal.PairDiscGermN7
import Q484.Readout.SectionRadius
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
set_option backward.isDefEq.respectTransparency true
include hexp hD in
theorem pairDiscOpenN7 {dim d k m N J₀ bad : ℕ} [NeZero N]
    {β G T : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [NumberField L]
    (τ : L →ₐ[ℚ] ℂ) (ζ : Lˣ) (hζ : τ (ζ : L) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin d ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : G → L) (Y : G → Option (Fin dim) → E.ambientPoints L)
    (hy : ∀ g, g ∉ skipped → mixedKeep C (Y g))
    (ψ : L →ₐ[K] ℂ) (heq : τ.toRingHom = ψ.toRingHom)
    (i : L) (hi : τ i = Complex.I)
    (P Z : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) ℂ) (M bits D : ℕ)
    (hd : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
    {B R W eta H r ε R₀ : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ u (z : (Unit ⊕ (Option (Fin dim) × ρ)) → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (P u)‖ ≤ B)
    (hZ : ∀ u (z : (Unit ⊕ (Option (Fin dim) × ρ)) → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (Z u)‖ ≤ R)
    (heta : 0 < eta) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε) (hrR : r < R₀)
    
    (f den tail : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    :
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
    (∀ g : G, g ∉ skipped → ∀ j : Option (Fin dim), ∀ w : Fin n → ℂ, ‖w‖ < R₀ →
      (restrictPoints E.total (embeddingArrow ψ) (Y g j) +
        exp (t.symm w)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    (∀ u : BoundedFrequency d m, ∀ g ∉ skipped, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      f u g v * Complex.exp (eval (z g v) (Z u) -
        ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * v j) =
        ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (label g))) →
    ∃ q : BoundedFrequency d m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) L,
      (∀ u, (q u).totalDegree ≤ D ∧
        (∀ e, ∃ l n : ℤ, (2 : L)^bits * (q u).coeff e = (l : L) + (n : L) * i) ∧
        (∀ ψ : L →+* ℂ, (∑ e ∈ (q u).support, ‖ψ ((q u).coeff e)‖) ≤
          ((D : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)) * (B * Real.exp R + 2 / (2 : ℝ)^bits))) ∧
      ∃ χ : G → G →* Lˣ, (∀ x g, χ x g = ζ ^ (dotProduct (label x) (label g)).val) ∧
      ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (fun g => a g (q u))).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label)
            (fun _ => label.bijective) (fun _ => V) J₀ s u + A + E ∧
        A.rank ≤ bad ∧ ∀ x y, ‖E x y‖ ≤ ε / r^J₀ := by
  intro z a good keep phase
  refine pairDiscGermN7 (k:=k) (β:=β) C hexp t der hD τ ζ hζ label hm V skipped budget
    e h x Y hy ψ heq i hi P Z M bits D hd hB hW hP hZ heta hr hr' hε hrR f den tail good ?_ phase
  intro g hg q v hv
  have hz : ∀ j, DifferentiableOn ℂ (fun b : ℂ => z g (b • v) j) (Metric.ball 0 R₀) := by
    rintro (⟨⟩ | ⟨j,l⟩)
    · change DifferentiableOn ℂ (fun b : ℂ => ψ (x g) + b * v (h.symm (.inl ()))) _
      fun_prop
    · let p := fun b : ℂ => fun i : Fin n => b * v (mixedBlock e h j i)
      have hp : DifferentiableOn ℂ p (Metric.ball 0 R₀) := by
        unfold p
        fun_prop
      have hm' : Set.MapsTo p (Metric.ball 0 R₀) (Metric.ball 0 R₀) := by
        intro b hb
        rw [Metric.mem_ball, dist_zero_right] at hb ⊢
        apply lt_of_le_of_lt _ hb
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
        intro i
        simp [p, norm_mul, hv]
      exact (sectionAt_differentiable C hexp t _ (C.coord l) (keep g hg j)).comp hp hm'
  have hall (Q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) ℂ) :
      DifferentiableOn ℂ (fun b : ℂ => eval (z g (b • v)) Q) (Metric.ball 0 R₀) := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      fun_prop
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact ha.mul (hz i)
  exact hall _

end
end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscOpenN7


