import Q484.HeightFull.N7BaseArch24
import Q484.MixedFull.MixedGridArchRows
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem n7DiscPresent25 {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type}
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (grid : (Fin dim → ZMod N) → FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (idx : (Fin dim → ℕ) → Fin l → ℕ)
    (mon : (Fin dim → ℕ) → (Fin n ⊕ T) →₀ ℕ)
    (bad' : InfinitePlace F → Finset (Fin dim → ZMod N)) (B : ℝ) (hB : 0 ≤ B) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    let Y := fun i (t : Option (Fin dim)) => (gridBlock 0 label (grid i) (t.map e)).1
    let baseJet := fun u i k =>
      (mixedGridPolynomial e h C (fun a => D a) label (grid i) A J (q u) (idx k)).coeff (mon k)
    (∀ (v : InfinitePlace F) i, i ∉ bad' v → ∃ hy : mixedKeep C (Y i),
      ∀ t j, ‖v.embedding (sectionValue C.U (C.coord j) (Y i t).toMul.left (hy t))‖ ≤ Real.exp B) →
    ∀ (v : InfinitePlace F) i, i ∉ bad' v →
      ∃ (x : Unit ⊕ (Option (Fin dim) × ρ) → F)
        (a : Unit ⊕ (Option (Fin dim) × ρ) → (Fin l → ℕ) → F),
        (∀ t, ‖v.embedding (x t)‖ ≤ Real.exp B) ∧
        (∀ t, algebraicJet (fun j => zeroWordD W j) (aeval x) (X t) = a t) ∧
        ∀ u (k : Fin dim → ℕ), (∑ j, k j) ≤ J →
        ∃ (j : Fin l → ℕ) (m : (Fin n ⊕ T) →₀ ℕ),
          baseJet u i k = (mixedDiscJet e h (x (.inl ())) A J (letterCoeff (q u) a) j).coeff m := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W Y baseJet hY v i hi
  obtain ⟨hy,hval⟩ := hY v i hi
  let x := ((grid i).1.val : F) / N
  refine ⟨mixedTuple C x (Y i) hy, mixedCoordinates e h C (fun t => D t) x (Y i),
    ?_, mixedCoordJet e h C D P hp x (Y i) hy, ?_⟩
  · rintro (⟨⟩ | ⟨t,j⟩)
    · change ‖v.embedding x‖ ≤ _
      simp only [x,map_div₀,map_natCast,norm_div,Complex.norm_natCast]
      exact (div_le_one_of_le₀ (by exact_mod_cast (grid i).1.isLt.le) (by positivity)).trans
        (Real.one_le_exp_iff.mpr hB)
    · exact hval t j
  · intro u k _
    exact ⟨idx k,mon k,rfl⟩
#print axioms n7DiscPresent25
end Q484.HeightFull