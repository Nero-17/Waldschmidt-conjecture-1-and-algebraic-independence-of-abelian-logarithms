import U29ActualAssignedMass
import Q484.Scales.PhysicalLimit
import Q484.Scales.PhysicalCut
import Q484.Upper.PhysicalCard
import Q484.Upper.PhysicalMass
import Q484.Spectral.LaurentError

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Upper NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Q484.Scales Filter

/-- The cutoff is the paper level. The shift N and fractional precision b
remain independent inputs, with the width and digit constraints explicit. -/
theorem u29_actual_truncation_budget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, let U := auxU k (seq j);
    ∀ {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (s d A ρ t b digits N : ℕ) (B budget : ℝ)
    (places : Finset (Ideal (𝓞 F))),
    s ≤ U → d ≤ 2^U → t = U^100 → digits = 2^U →
    Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(U^2) →
    b ≤ 2^(2*U^2) → N ≤ 2^(2*U^2) →
    ∀ (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (lift : Ideal (𝓞 F) → L → F)
    (hlift : ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
      ‖σ (lift v i)‖ ≤ budget)
    (hbudget : budget ≤ 2^digits)
    (hN : t*(b+s*(b+b)+b)+b ≤ N),
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let weight := fun z : T =>
      if good z.1.val z.2.1 z.2.2 then z.2.2 (lift z.1.val z.2.1) else 0
    let shift := t*(b+s*(b+b)+b)
    ∀ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State (EndIndex s d) ℂ)
      (left : T → Matrix (EndIndex s d) State ℂ)
      (P : T → Fin s → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : T → Fin s → Fin 2 → Matrix (Fin ρ) State ℂ),
      (∀ z j a k i l, EntryRange digits B (blocks z j a k i l)) →
      (∀ z i l, EntryRange digits B (right z i l)) →
      (∀ z i l, EntryRange digits B (left z i l)) →
      (∀ z (j : Fin s) a, change z j.val a = P z j a * Q z j a) →
      (∀ z j a x y, ‖P z j a x y‖ ≤ 2^digits) →
      (∀ z j a x y, ‖Q z j a x y‖ ≤ 2^digits) →
      ∃ (c' : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P' : T → Fin s → Fin 2 → Matrix State (Fin ρ) GaussianInt[X])
        (Q' : T → Fin s → Fin 2 → Matrix (Fin ρ) State GaussianInt[X])
        (L' : T → Matrix (EndIndex s d) State GaussianInt[X])
        (R' : T → Matrix State (EndIndex s d) GaussianInt[X])
        (q : T → GaussianInt[X]),
        (∀ z (w : Fin s → Fin 2) n, ∀ hn : n < s,
          let U := assignedBlocks (repeatedInput I (blocks z n (w ⟨n,hn⟩))) +
            change z n (w ⟨n,hn⟩)
          let S := assignedStation (c' z) (P' z) (Q' z) w n
          let V := S.map (gaussianEval gaussianPlus (b+b) 2)
          let M := (Fintype.card State : ℝ) *
            (2^digits + ρ * ((2:ℝ)^digits * 2^digits) + assignedDigitError ρ b digits)
          ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧
          (∀ i j, ‖U i j - V i j‖ ≤ assignedDigitError ρ b digits) ∧
          entryDegreeLE S ((b+digits+1)+(b+digits+1)) ∧
          ∀ i j, gaussianMass (S i j) ≤ assignedDigitMass ρ b digits) ∧
        (∀ z, entryDegreeLE (L' z) (b+digits+1)) ∧
        (∀ z, entryDegreeLE (R' z) (b+digits+1)) ∧
        (∀ z i j, gaussianMass (L' z i j) ≤ 2*((b+digits+1 : ℕ) : ℝ)) ∧
        (∀ z i j, gaussianMass (R' z i j) ≤ 2*((b+digits+1 : ℕ) : ℝ)) ∧
        (∀ z (x : Entry s d),
          ‖assignedLeft (left z) x‖ ≤ Fintype.card State * ((2:ℝ)^digits + 1/2^b) ∧
          ‖assignedCol (R' z) b x‖ ≤ (2:ℝ)^digits + 1/2^b ∧
          (∀ i j, ‖assignedLeft (left z) x i j - assignedRow (L' z) b x i j‖ ≤ 1/2^b) ∧
          (∀ i j, ‖assignedRight (right z) x i j - assignedCol (R' z) b x i j‖ ≤ 1/2^b)) ∧
        (∀ z, ‖weight z - gaussianEval gaussianPlus N 2 (q z) * (2:ℂ)^shift‖ ≤ 1/2^b) ∧
        (∀ z, (q z).natDegree ≤ N-shift+digits+1) ∧
        (∀ z, gaussianMass (q z) ≤ 2*((N-shift+digits+1 : ℕ) : ℝ)) ∧
        (∀ z, weight z = 0 → q z = 0) ∧
        (∀ j : ChainEntries s d t,
          gaussianMass (∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) j) ≤
            assignedMassBound (fun _ : T => A) (fun _ => I) (fun _ => H) (fun _ => ρ)
              s t (fun _ => b) (fun _ => digits) (fun _ => 2*((N-shift+digits+1 : ℕ) : ℝ))) ∧
        let poly := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) e
        let supp := fun e => gaussianSupport N (poly e)
        let coeffs := fun e => gaussianRealCoeff N (poly e)
        let tail := Real.sqrt ((∑ e, (∑ i ∈ supp e, |(coeffs e i : ℝ)|)^2) /
          (2^(seq j+1))^2)
        Real.sqrt (∑ e, ((∑ i ∈ supp e, (coeffs e i : ℝ) * (2:ℝ)^i) -
          dyadicTrunc (supp e) (coeffs e) (seq j))^2) ≤ tail ∧
        tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) := by
  filter_upwards [scale.physical_limit hk] with j lim
  intro U F L instF nf instL H I ftH deH ftI deI s d A ρ t b digits N B budget places
    hs hd ht hdigits width choices hb hn good dec lift hlift hbudget hN
    T State weight shift blocks change right left P Q hc hr hl fact hp hq
  obtain ⟨c',P',Q',L',R',q,station,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass⟩ :=
    u29_actual_assigned_mass H I s d A ρ t b digits N B budget places good lift
      hlift hbudget hN blocks change right left P Q hc hr hl fact hp hq
  refine ⟨c',P',Q',L',R',q,station,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass,?_⟩
  intro poly supp coeffs tail
  refine ⟨Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ supp coeffs (seq j)),?_⟩
  have hu : 1024 ≤ U := lim.1
  have hsize : U^500 ≤ seq j := lim.2.1
  have hsq : U ≤ U^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have widen : (2:ℕ)^(2*U) ≤ 2^(2*U^2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hsq)
  have hw : Fintype.card (Fin A × (I × H)) ≤ 2^(2*U^2) :=
    (Nat.le_add_right _ _).trans (width.trans widen)
  have hρ : ρ ≤ 2^(2*U^2) := (Nat.le_add_left _ _).trans (width.trans widen)
  have hT : Fintype.card T ≤ 2^(2*U^2) :=
    choices.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hdigits' : digits ≤ 2^(2*U^2) := by
    rw [hdigits]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cut : 5*U*t + 2*(2*U^2) + 6 + (5*(2*U^2)+6)*(s+2)*t + U^380 ≤ seq j := by
    rw [ht]
    have pos : 0 < 4*U^102 := by
      have : 0 < U := by omega
      positivity
    exact (Nat.le_mul_of_pos_right _ pos).trans (physical_cut hu hs hsize)
  have bound := physicalMass (fun _ : T => ρ) (L := 2*U^2) (J := 5*U*t) (s := s) (t := t) (U := U)
    hT hw (fun _ => hρ) hn hb hdigits' (physicalChainCard t hs hd) cut
  exact (gaussianMass_truncation poly N (seq j) _
    (fun e => (gaussianReal_mass N (poly e)).trans (mass e))).trans bound

#print axioms u29_actual_truncation_budget
end Q484.Unnumbered20
