import U29ActualTraceBlocks
import Q484.Tensor.AssignedDigits
import Q484.Tensor.AssignedEndpoints
import Q484.Tensor.AssignedScalar
import Q484.Tensor.AssignedMass

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Upper NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Apply after opening U29TraceBlocks, with s = rows * ℓ and d the slice
width. The two correction factors are inputs, shared with the readout. -/
theorem u29_actual_assigned_mass {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (s d A ρ t b digits N : ℕ) (B budget : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (lift : Ideal (𝓞 F) → L → F)
    (hlift : ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
      ‖σ (lift v i)‖ ≤ budget)
    (hbudget : budget ≤ 2^digits)
    (hN : t*(b+s*(b+b)+b)+b ≤ N) :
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
        ∀ j : ChainEntries s d t,
          gaussianMass (∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) j) ≤
            assignedMassBound (fun _ : T => A) (fun _ => I) (fun _ => H) (fun _ => ρ)
              s t (fun _ => b) (fun _ => digits) (fun _ => 2*((N-shift+digits+1 : ℕ) : ℝ)) := by
  intro T State weight shift blocks change right left P Q hc hr hl fact hp hq
  have hw (z : T) : ‖weight z‖ ≤ 2^digits := by
    unfold weight
    split
    · rename_i h
      exact (hlift _ z.1.property z.2.1 z.2.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans hbudget
    · rw [norm_zero]; positivity
  let c := fun (z : T) (j : Fin s) => blocks z j.val
  choose c' P' Q' hS using fun z =>
    assignedDigits (c z) (P z) (Q z) b digits
      (fun j a k i l => (hc z j.val a k i l).2) (hp z) (hq z)
  choose L' R' dl dr ml mr ep using fun z =>
    assignedEndpoints (left z) (right z) b digits
      (fun i j => (hl z i j).2) (fun i j => (hr z i j).2)
  obtain ⟨q,err,dq,mq,hzero⟩ := assignedScalars weight (fun _ => b) (fun _ => b+b)
    (fun _ => b) s t N b digits hw (fun _ => hN)
  refine ⟨c',P',Q',L',R',q,?_,dl,dr,ml,mr,ep,err,dq,mq,hzero,?_⟩
  · intro z w n hn
    have he := hS z w n hn
    have eq : assignedComplex (c z) (P z) (Q z) w n =
        assignedBlocks (repeatedInput I (blocks z n (w ⟨n,hn⟩))) + change z n (w ⟨n,hn⟩) := by
      simp only [assignedComplex,stationAtBit,dif_pos hn,c]
      exact congrArg (fun M => assignedBlocks (repeatedInput I (blocks z n (w ⟨n,hn⟩))) + M) (fact z ⟨n,hn⟩ (w ⟨n,hn⟩)).symm
    simp only [eq] at he
    exact he
  · exact assignedMass (A:=fun _ : T => A) (ρ:=fun _ => ρ)
      (I:=fun _ => I) (H:=fun _ => H) (t:=t)
      c' P' Q' L' R' q (fun _ => b) (fun _ => digits)
      (fun _ => 2*((N-shift+digits+1 : ℕ) : ℝ))
      (fun z w n hn => (hS z w n hn).2.2.2.2) ml mr mq

#print axioms u29_actual_assigned_mass
end Q484.Unnumbered20
