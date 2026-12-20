import Q484.MixedFull.MixedHeightSample

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem mixedGridPolynomial_reg {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type} [Fintype T] [DecidableEq T]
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
    ∀ w u (y : FullGrid (Fin n ⊕ T) N), y ∉ mixedHeightBad (bad w) →
      ∀ j m, ‖w.embedding ((mixedGridPolynomial e h C (fun a => D a) label y A J (q u) j).coeff m)‖ ≤
        (2 : ℝ) ^ aa w := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hpA hwA hG hB hb aa hcost w u y hy j m
  have hh (a : Option T) : mixedHeightProj a y ∉ bad w := by
    intro ha
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha⟩)
  exact (mixedGridPolynomial_arch e h C label y A J q D P hp d b H G B hd he hc hw hpA hwA
    hG hB w.embedding (mixedRowHeight_bound e C label pureLabel hl y w.embedding
      (fun a => hb w _ (hh a))) u j m).trans (hcost w)

end
end Q484.Mixed
