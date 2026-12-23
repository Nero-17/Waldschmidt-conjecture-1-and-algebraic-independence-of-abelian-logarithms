import U29FixedFullSupportTail
import U29FixedDegreeBudget
import U29FixedDigitStations
import U29FixedEndpointWeights
import Q484.Tensor.AssignedDegree
import Q484.Criterion.EntryLabels

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Upper Q484.Scales Polynomial Filter
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem u29_fixed_mass_degree_application {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU k₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let t := U^100
    ∀ (T H I : Type) [Fintype T] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (s d A ρ : ℕ), s ≤ U → d ≤ 2^U →
      Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U) →
      Fintype.card T ≤ 2^(U^2) →
      let State := Fin A × (I × H)
      let N := t*(b+s*(b+b)+b)+b
      let D := b+k+1
      ∀ (B : ℝ)
        (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
        (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
        (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ)
        (left : T → Matrix (EndIndex s d) State ℂ)
        (right : T → Matrix State (EndIndex s d) ℂ)
        (weight : T → ℂ),
        (∀ z i a l x y, EntryRange k B (blocks z i a l x y)) →
        (∀ z i a x y, EntryRange k B (P z i a x y)) →
        (∀ z i a x y, EntryRange k B (Q z i a x y)) →
        (∀ z x y, EntryRange k B (left z x y)) →
        (∀ z x y, EntryRange k B (right z x y)) →
        (∀ z, EntryRange k B (weight z)) →
        ∀ F : ℂ → GaussianInt[X], F 0 = 0 →
        (∀ z : ℂ, ‖z‖ ≤ 2^k →
          (F z).natDegree ≤ D ∧ gaussianMass (F z) ≤ 2*(D:ℝ) ∧
          ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) →
        let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => F x * Polynomial.X^b)
        let P' := fun z (i : Fin s) j => (P z i.val j).map F
        let Q' := fun z (i : Fin s) j => (Q z i.val j).map F
        let L' := fun z => (left z).map F
        let R' := fun z => (right z).map F
        let q := fun z => F (weight z)
        let p := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) e
        let supp := fun e => gaussianSupport N (p e)
        let coeffs := fun e => gaussianRealCoeff N (p e)
        let massSq := fun e => (∑ i ∈ supp e, |(coeffs e i : ℝ)|)^2
        (∀ z i a l, entryDegreeLE (c' z i a l) (2*b+k+1)) ∧
        (∀ z i a, entryDegreeLE (P' z i a) D) ∧
        (∀ z i a, entryDegreeLE (Q' z i a) D) ∧
        (∀ z, entryDegreeLE (L' z) D) ∧ (∀ z, entryDegreeLE (R' z) D) ∧
        (∀ z, (q z).natDegree ≤ D) ∧ (∀ z, weight z = 0 → q z = 0) ∧
        max (2*b+k+1) (D+D) ≤ 2*D ∧ D+t*(D+s*(2*D)+D) ≤ 2*N ∧
        (∀ z, (q z).natDegree+t*(D+s*(2*D)+D) ≤ 2*N) ∧
        N ≤ 2^(2*U) ∧ (∀ e, (p e).natDegree ≤ 2*N) ∧
        Real.sqrt ((∑ e, massSq e) / ((2:ℝ)^(seq j+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        Real.sqrt ((∑ x : StationStreams s d t, massSq (streamEntries s d t x)) /
          ((2:ℝ)^(seq j+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) := by
  filter_upwards [u29_fixed_degree_budget scale hk C₀,
    u29_fixed_full_support_tail scale hk C₀] with j degree tail
  intro U k b t T H I ft fh dh fi di s d A ρ hs hd width card State N D
  intro B blocks P Q left right weight hb hp hq hl hr hw F hz hF c' P' Q' L' R' q p supp coeffs massSq
  obtain ⟨_,step,total,radius,_⟩ := degree s hs
  have st (z : T) := u29_fixed_digit_stations
    (fun i : Fin s => blocks z i.val) (fun i : Fin s => P z i.val)
    (fun i : Fin s => Q z i.val) b k
    (fun i a l x y => (hb z i.val a l x y).2)
    (fun i a x y => (hp z i.val a x y).2)
    (fun i a x y => (hq z i.val a x y).2) F hF
  have ep (z : T) := u29FixedEndpointWeights (left z) (right z) (weight z) b k t F hz hF
    (fun x y => (hl z x y).2) (fun x y => (hr z x y).2) (hw z).2
  have dq (z : T) : (q z).natDegree ≤ D := (ep z).2.2.2.2.2.2.1
  have dhit := tail T H I s d A ρ hs hd width card c' P' Q' L' R' q
    (fun z w i hi => ((st z).2.2.2.2 w i hi).2.2.2.2)
    (fun z => (ep z).2.2.1) (fun z => (ep z).2.2.2.1)
    (fun z => (ep z).2.2.2.2.2.2.2.1)
  refine ⟨fun z => (st z).1,fun z => (st z).2.1,fun z => (st z).2.2.1,
    fun z => (ep z).1,fun z => (ep z).2.1,dq,fun z => (ep z).2.2.2.2.2.2.2.2,
    step,total,fun z => (Nat.add_le_add_right (dq z) _).trans total,radius,?_,dhit.2.2.1,?_⟩
  · have budget : D+t*(D+s*(D+D)+D) ≤ 2*N := by rw [← two_mul D]; exact total
    exact assignedDegree (A:=fun _ : T => A) (ρ:=fun _ => ρ)
      (I:=fun _ => I) (H:=fun _ => H) t b b k N
      (fun _ : Unit => c') (fun _ => P') (fun _ => Q') (fun _ => q)
      (fun _ => L') (fun _ => R') (fun _ => dq)
      (fun _ z w i hi => ((st z).2.2.2.2 w i hi).2.2.2.1)
      (fun _ z => (ep z).1) (fun _ z => (ep z).2.1) budget ()
  · rw [(streamEntries s d t).sum_comp massSq]
    exact dhit.2.2.1

#print axioms u29_fixed_mass_degree_application
end Q484.Unnumbered20
