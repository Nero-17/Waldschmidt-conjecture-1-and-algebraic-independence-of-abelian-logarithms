import Q484.MixedFull.MixedGridReg

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem n7DiscIndex26 {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type} [Fintype T] [DecidableEq T]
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
      (mon : U → (Fin s → ZMod N) → (Fin l → ℕ) → (Fin n ⊕ T) →₀ ℕ),
    let baseJet := fun u i j => (P₀ u (grid i) j).coeff (mon u i j)
    ∀ (w : InfinitePlace F) u i, grid i ∉ mixedHeightBad (bad w) →
      ∀ j, (∑ t, j t) ≤ J → ‖w.embedding (baseJet u i j)‖ ≤ (2 : ℝ) ^ aa w := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hpA hwA hG hB hb aa hcost P₀ s grid mon baseJet w u i hi j hj
  dsimp only [baseJet,P₀]
  rw [max_eq_left hj]
  exact mixedGridPolynomial_reg e h C label pureLabel hl bad A J q D P hp d b H G B
    hd he hc hw hpA hwA hG hB hb aa hcost w u (grid i) hi j (mon u i j)
#print axioms n7DiscIndex26
end
end Q484.HeightFull