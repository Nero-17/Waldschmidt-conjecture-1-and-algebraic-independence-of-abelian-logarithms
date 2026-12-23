import JMapSevenN7FullSchemeSequence
import JMapSevenN7FullChartFlat
import Q484Recovery026

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 8192

/-- Use the quotient module of the specified algebra, just as in
`n7FullFlatConclusion`, before specializing to the full chart ring. -/
abbrev N7SchemeQuotientFlat (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    (H : Ideal R) : Prop := Module.Flat O (R ⧸ H)

/-- External torsion separation on the full chart model, stated only in
terms of the reductions of actual points and their scheme lifts. -/
def N7FullSchemeCorpetInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (π : n7_integer_ring M) (hirr : Irreducible π)
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I),
      let O := n7_integer_ring M
      let T := {v : I → L | ∃ (Q : A.pointsOver L)
        (h : inChart (Q.toMul.left ≫ f) j),
        ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
      let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) T
      let R := MvPolynomial I O ⧸ C
      let z := Ideal.Quotient.mk C (MvPolynomial.X i)
      let t := algebraMap O R π
      let J := Ideal.span (Set.range (fun _ : Unit => z))
      let H := JPGeoSatIdeal t J
      let loc := algebraMap R (Localization.Away t)
      let ρ := ‖(n7_integer_map M π : L)‖
      let E := fun m : ℕ => Q484.Local.reductionIdeal (valuationSubring p L)
        (fun a => a.property) (local_norm p L).2.1 (ρ ^ m)
        (pow_pos (norm_pos_iff.mpr (n7_integer_small M π hirr).1) m)
      Module.Flat O R → N7SchemeQuotientFlat (↥O) R H → Ideal.map loc H = Ideal.map loc J →
      ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ k : ℕ, 0 < k ∧ k • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j)
          (a : ℕ → I → valuationSubring p L),
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ G : ℕ → R →+* valuationSubring p L,
        (∀ n, (G n).comp (Ideal.Quotient.mk C) = n7_chart_map (n7_integer_map M) (a n)) →
        (∀ n, (G n).comp (algebraMap O R) = n7_integer_map M) →
        (∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, N7SchemeLift (O := ↥O) (R := R) H
          ((Ideal.Quotient.mk (E m)).comp (G n))
          ((Ideal.Quotient.mk (E m)).comp (n7_integer_map M))) →
        ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i

theorem n7FullSchemeCorpetInput (sep : N7FullSchemeCorpetInput) :
    N7ReductionCorpetInput := by
  classical
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht O coeffMap π hirr
  intro A I hI f hf hproj i j S D c x B z J _ _ _
  intro P tors hj a ha hD hlim
  have mem (n : ℕ) : a n ∈ S := ⟨P n,hj n,ha n⟩
  have limit : Tendsto (fun n => n7_dm_dist (p := p) (L := L) (I := I)
      M π S i (a n) (mem n)) atTop (𝓝 0) := hlim
  have flat := n7FullChartFlat (p := p) (L := L) (K := K) (I := I)
    M π hirr A f hproj j i
  have separate := sep p L dense K M π hirr A I f hproj i j
    flat.1 flat.2.1 flat.2.2.1 P tors hj a ha
  refine Exists.elim (n7FullSchemeSequence (p := p) (L := L) (K := K) (I := I)
    M π hirr A f hproj i j) (fun φ hφ => Exists.elim hφ (fun N hN => ?_))
  -- Use the identical chart-evaluation witnesses as the sequence theorem.
  let F := fun n : ℕ => (chartEval (a n) D (integralChartIdeal_eval (mem n))).comp
    (n7_chart_inclusion c x)
  let G := fun n : ℕ => (F n).comp φ
  have facts := hN.2.2 P hj a mem ha
  exact separate G (fun n => (facts.1 n).1) (fun n => (facts.1 n).2.1)
    (facts.2.2.mp (facts.2.1.mp limit))

theorem n7FullSchemeTorsionLower (sep : N7FullSchemeCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ {y : Spec (.of L) ⟶ space I K |
      ∃ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y},
      inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ 2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0 :=
  n7_recovery026_torsion_lower (n7FullSchemeCorpetInput sep)
    p L dense K M π hirr A I f hf i

#print axioms N7SchemeQuotientFlat
#print axioms N7FullSchemeCorpetInput
#print axioms n7FullSchemeCorpetInput
#print axioms n7FullSchemeTorsionLower
end
end Q484.PackSeven
