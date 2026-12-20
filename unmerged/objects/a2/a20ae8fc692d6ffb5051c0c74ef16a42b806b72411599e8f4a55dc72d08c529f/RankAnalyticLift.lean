import Q484.Height.BernardiActualExp

namespace Q484.Height
open Filter Topology
open scoped Classical

local instance rankLiftPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

/-- The topology on homogeneous representatives is induced from affine three-space.
Projecting away the nonzero scalar gives the projective topology. -/
noncomputable def rankConeTopology {G F : Type} [Field F] [TopologicalSpace F]
    (X Y Z : G → F) : TopologicalSpace G :=
  TopologicalSpace.coinduced (Prod.fst : G × Fˣ → G)
    (TopologicalSpace.induced (fun a : G × Fˣ =>
      ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)) inferInstance)

theorem rankConeChart {G F : Type} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T2Space F] [TopologicalSpace G]
    (X Y Z : G → F) (h : ‹TopologicalSpace G› = rankConeTopology X Y Z)
    (o : G) (hy : Y o ≠ 0) :
    (∀ᶠ A in 𝓝 o, Y A ≠ 0) ∧ ContinuousAt (fun A => X A / Y A) o ∧
      ContinuousAt (fun A => Z A / Y A) o := by
  let r := fun a : G × Fˣ =>
    ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
  letI : TopologicalSpace (G × Fˣ) := TopologicalSpace.induced r inferInstance
  have cr : Continuous r := continuous_induced_dom
  have cy : Continuous (fun a : G × Fˣ => (a.2 : F) * Y a.1) := cr.snd.fst
  have op (U : G → F) (cu : Continuous (fun a : G × Fˣ => (a.2 : F) * U a.1))
      (s : Set F) (hs : IsOpen s) :
      IsOpen {A | Y A ≠ 0 ∧ U A / Y A ∈ s} := by
    rw [h]
    change IsOpen {a : G × Fˣ | Y a.1 ≠ 0 ∧ U a.1 / Y a.1 ∈ s}
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have ny : (a.2 : F) * Y a.1 ≠ 0 := mul_ne_zero a.2.ne_zero ha.1
    have mem : ((a.2 : F) * U a.1) / ((a.2 : F) * Y a.1) ∈ s := by
      rw [mul_div_mul_left _ _ a.2.ne_zero]
      exact ha.2
    filter_upwards [cy.continuousAt.eventually_ne ny,
      (cu.continuousAt.div cy.continuousAt ny).preimage_mem_nhds (hs.mem_nhds mem)] with b hb hm
    exact ⟨right_ne_zero_of_mul hb, by
      change ((b.2 : F) * U b.1) / ((b.2 : F) * Y b.1) ∈ s at hm
      rwa [mul_div_mul_left _ _ b.2.ne_zero] at hm⟩
  have cont (U : G → F) (cu : Continuous (fun a : G × Fˣ => (a.2 : F) * U a.1)) :
      ContinuousAt (fun A => U A / Y A) o := by
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨t, hts, ht, ho⟩ := mem_nhds_iff.mp hs
    exact Filter.mem_of_superset ((op U cu t ht).mem_nhds (show o ∈ _ from ⟨hy, ho⟩))
      fun _ ha => hts ha.2
  exact ⟨Filter.mem_of_superset ((op Y cy Set.univ isOpen_univ).mem_nhds
    (show o ∈ _ from ⟨hy, Set.mem_univ _⟩)) fun _ ha => ha.1,
    cont X cr.fst, cont Z cr.snd.snd⟩

noncomputable def rankProjectiveTopology (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes) :
    TopologicalSpace (bernardiFibre W q) :=
  rankConeTopology (bernardiActualX W q.val)
    (fun A => if A = 0 then 1 else bernardiActualY W q.val A)
    (fun A => if A = 0 then 0 else 1)

theorem rankAnalyticLift (W : WeierstrassCurve.Affine ℤ)
    [T : ∀ q, TopologicalSpace (bernardiFibre W q)]
    (h : ∀ q, T q = rankProjectiveTopology W q) :
    ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A := by
  intro q
  let Y := fun A : bernardiFibre W q => if A = 0 then 1 else bernardiActualY W q.val A
  let Z := fun A : bernardiFibre W q => if A = 0 then (0 : ℚ_[q.val]) else 1
  obtain ⟨ny, cx, cz⟩ := rankConeChart (bernardiActualX W q.val) Y Z (h q) 0 (by simp [Y])
  refine ⟨_, fun _ => 1, _, cx, continuousAt_const, cz, ?_, one_ne_zero, ?_, ?_⟩
  · exact zero_div _
  · simp [Z]
  · filter_upwards [ny] with A ha hA
    simp only [Y, Z, if_neg hA] at ha ⊢
    exact ⟨div_ne_zero one_ne_zero ha, by rw [one_div, div_eq_mul_inv],
      by rw [one_div, mul_inv_cancel₀ ha]⟩

#print axioms rankAnalyticLift
end Q484.Height
