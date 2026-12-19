import Q484.HeightFull.N7DiscConv27

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.Main Q484.HeightGrid
theorem n7ArchPaid28 {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type} [Fintype T] [DecidableEq T]
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (bad : InfinitePlace F → Finset (FullGrid (Fin n) N)) (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)

    ∀ (d b : ℕ) (H G B : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp H) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((W t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → 0 ≤ B →
    (∀ w z, z ∉ bad w → rowHeight C 0 pureLabel z (w.embedding : F →+* ℂ) ≤ Real.exp B) →
    ∀ aa : InfinitePlace F → ℝ,
    (∀ w, mixedGridArchBound ρ dim l A J d b H G B ≤ (2 : ℝ) ^ aa w) →
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C (fun a => D a) label y A (max J (∑ i, j i)) (q u) j
    ∀ {s : ℕ} (grid : (Fin s → ZMod N) → FullGrid (Fin n ⊕ T) N)
      (lost : Finset (Fin s → ZMod N))
      (cover : ∀ w i, grid i ∈ mixedHeightBad (bad w) → i ∈ lost)
      (u : U) (i : Fin s → ZMod N), i ∉ lost →
    ∀ (dir : Fin l ≃ Letter (Fin n ⊕ T)) (χ : T → ℤ) (t : Fin l) (M : ℝ),
    (∑ z, |(χ z : ℝ)|) ≤ M →
    let y := grid i
    let Q := correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul χ t
      (markedWeight (Fin n) χ t (fun a => (gridWeight dir χ a : F))) A
    let count := (Fintype.card (JetIndex l (J+1)) : ℝ)
    let vars := Fintype.card (Fin n ⊕ T)
    let size := ((A : ℝ)+1)^vars
    let bound := count * (size * ((size * (((A : ℝ)+1) * (max 1 M)^A)) *
      (2 ^ vars * max 1 M)^J))
    ∀ (k : Fin l → ℕ), (∑ a, k a) ≤ J → ∀ m : (Fin n ⊕ T) →₀ ℕ,
    let value := (jetConvolution (P₀ u y) Q k).coeff m
    let cap := fun σ : F →+* ℂ => count *
      (((((2 * (A+J) + A : ℕ) : ℝ)+1)^vars) * ((2:ℝ)^aa (InfinitePlace.mk σ) * bound))
    (∀ σ : F →+* ℂ, ‖σ value‖ ≤ cap σ) ∧
    ∀ (places : Finset (F →+* ℂ)) (weight : (F →+* ℂ) → ℝ),
      (∀ σ ∈ places, 0 ≤ weight σ) →
      (∑ σ ∈ places, weight σ * ‖σ value‖) ≤ ∑ σ ∈ places, weight σ * cap σ := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hpA hwA hG hB hb aa hcost P₀ s grid lost cover u i hi
  intro dir χ t M hχ y Q count vars size bound k hk m value cap
  have pointwise (σ : F →+* ℂ) : ‖σ value‖ ≤ cap σ := by
    have hval := n7DiscConv27 e h C label pureLabel hl bad A J q D P hp d b H G B
      hd he hc hw hpA hwA hG hB hb aa hcost grid (InfinitePlace.mk σ) u i
      (fun hbad => hi (cover _ i hbad)) dir χ t M hχ k hk m
    rw [InfinitePlace.norm_embedding_eq] at hval
    exact hval
  refine ⟨pointwise, ?_⟩
  intro places weight hwgt
  exact Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (pointwise σ) (hwgt σ hσ)
#print axioms n7ArchPaid28
end
end Q484.HeightFull