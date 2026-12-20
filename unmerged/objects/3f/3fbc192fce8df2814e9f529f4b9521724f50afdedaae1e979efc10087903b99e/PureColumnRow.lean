import Q484.QuantFull.RowConvolution
import Q484.QuantFull.PureColumnJoint
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Readout Q484.Main Q484.Local Q484.CompareFull NumberField
open MvPolynomial Q484.Smooth
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n dim l N m J : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    {Ω V : Type} [Fintype V] (freq : Ω → BoundedFrequency l m)
    (P : Ω → FullGrid (Fin n ⊕ T) N → (Fin l → ℕ) → MvPolynomial V F)

theorem pureColumnRow {D : ℕ} {H B : ℝ}
    (bad : InfinitePlace F → Finset (FullGrid (Fin n ⊕ T) N))
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D)
    (hj : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ a,
      (P u y j).coeff a = z) H)
    (ha : ∀ v u y, y ∉ bad v → ∀ j, (∑ i, j i) ≤ J → ∀ a,
      ‖v.embedding ((P u y j).coeff a)‖ ≤ B) :
    let Q := fun u y k => (MvPolynomial.C : F →+* MvPolynomial V F)
      (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
        (fun i => (pureColumnWeight e ιe (freq u) i : F)) k)
    let raw := fun u y => jetConvolution (P u y) (Q u y)
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ a,
      (raw u y k).coeff a = z)
      (H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) +
        Real.log (((Fintype.card (JetIndex l (J+1)) : ℝ) + 1) *
        ((D : ℝ) + 1) ^ Fintype.card V))) ∧
    (∀ v u y, y ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ a,
      ‖v.embedding ((raw u y k).coeff a)‖ ≤
        (Fintype.card (JetIndex l (J+1)) : ℝ) *
          (((D : ℝ)+1)^Fintype.card V * (B*(max 1 (m:ℝ))^J))) := by
  intro Q raw
  constructor
  · intro y
    refine rowConvolutionJoint (D₂ := 0) (fun u => P u y) (fun u => Q u y)
      (fun u => hp u y) (fun u j _ => by simp [Q]) (hj y) ?_
    apply jointWithZero (pureColumnJoint e ιe label m J)
    rintro _ ⟨u,k,hk,a,rfl⟩
    simp only [Q,coeff_C]
    split
    · exact Or.inr ⟨freq u,y,k,hk,rfl⟩
    · exact Or.inl rfl
  · intro v u y hy
    refine jetConvolutionArch v.embedding (P u y) (Q u y) (hp u y) (ha v u y hy) ?_
    intro k hk a
    simp only [Q,coeff_C]
    split
    · exact rootJetArch v.embedding _ _ (pureColumnWeight e ιe (freq u))
        (NeZero.pos N) (pureColumnValue_pow e label y) (pureColumnWeight_real e ιe (freq u)) k hk
    · rw [map_zero,norm_zero]
      positivity

theorem pureColumnRowFinite (v : FinitePlace F) {b : ℝ} (u : Ω) (y : FullGrid (Fin n ⊕ T) N)
    (hp : ∀ k, (∑ i, k i) ≤ J → ∀ a, v ((P u y k).coeff a) ≤ b) :
    let Q := fun k => (MvPolynomial.C : F →+* MvPolynomial V F)
      (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
        (fun i => (pureColumnWeight e ιe (freq u) i : F)) k)
    ∀ k, (∑ i, k i) ≤ J → ∀ a, v ((jetConvolution (P u y) Q k).coeff a) ≤
      b * (v (J.factorial : F))⁻¹ := by
  intro Q
  refine rowConvolutionFinite v _ _ hp ?_
  intro k hk a
  simp only [Q,coeff_C]
  split
  · exact rootJetFinite v _ _ (pureColumnWeight e ιe (freq u))
      (NeZero.pos N) (pureColumnValue_pow e label y) k hk
  · rw [map_zero]
    exact inv_nonneg.mpr (v.val.nonneg _)

#print axioms pureColumnRow
#print axioms pureColumnRowFinite
end Q484.QuantTheta
