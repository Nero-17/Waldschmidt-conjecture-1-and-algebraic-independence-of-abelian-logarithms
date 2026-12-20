import Q484.MixedFull.MixedGridArch
import Q484.MixedFull.MixedOtherWBounds
import Q484.PositiveSection.ZeroDiscBad

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem mixedZeroCoord {l : ℕ} {I F : Type} [Field F] [Fintype I] (j : I) :
    algebraicJet (fun t => zeroWordD (0 : Fin l → I → MvPolynomial I F) t)
      (aeval (0 : I → F)) (X j) = 0 := by
  let D := zeroWordD (0 : Fin l → I → MvPolynomial I F)
  have hz (m : ℕ) (a : Fin m → Fin l) :
      aeval (0 : I → F) (wordDeriv (fun i => D i) a (X j)) = 0 := by
    cases m with
    | zero => simp [wordDeriv]
    | succ m =>
      have hh (n : ℕ) (w : Fin n → Fin l) : wordDeriv (fun i => D i) w 0 = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [wordDeriv, map_zero, ih]
      have h : D (a 0) (X j) = 0 := by simp [D,zeroWordD_apply]
      rw [wordDeriv,h,hh,map_zero]
  funext k
  change algebraicJet (fun i => D i) (aeval (0 : I → F)) (X j) k = 0
  simp [algebraicJet,wordCoefficient,hz]

theorem mixedGridPolynomial_arch {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type}
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    let Y := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
    ∀ (d b : ℕ) (H G B : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp H) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((W t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → 0 ≤ B → ∀ ψ : F →+* ℂ,
    (∀ (hy : mixedKeep C Y) i t, ‖ψ (sectionValue C.U (C.coord t)
      (Y i).toMul.left (hy i))‖ ≤ Real.exp B) →
    ∀ u j m, ‖ψ ((mixedGridPolynomial e h C (fun a => D a) label y A J (q u) j).coeff m)‖ ≤
      mixedGridArchBound ρ dim l A J d b H G B := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W Y d b H G B hd he hc hw hpA hwA hG hB ψ hY u j m
  let x := (y.1.val : F) / N
  by_cases hy : mixedKeep C Y
  · have ht (i) : ‖ψ (mixedTuple C x Y hy i)‖ ≤ Real.exp B := by
      rcases i with ⟨⟩ | ⟨i,t⟩
      · change ‖ψ x‖ ≤ _
        simp only [x,map_div₀,map_natCast,norm_div,Complex.norm_natCast]
        exact (div_le_one_of_le₀ (by exact_mod_cast y.1.isLt.le) (by positivity)).trans
          (Real.one_le_exp_iff.mpr hB)
      · exact hY hy i t
    exact mixedDiscArch e h q A J W d b H G B hd he hc hw hpA hwA hG hB ψ
      (mixedTuple C x Y hy) ht _ (mixedCoordJet e h C D P hp x Y hy) u j m
  · change ‖ψ ((mixedDiscJet e h x A J (letterCoeff (q u)
        (mixedCoordinates e h C (fun i => D i) x Y)) j).coeff m)‖ ≤ _
    rw [mixedCoordinates, dif_neg hy, mixedDiscJet, zeroDiscBad h x 0]
    have hw0 : jointEnvelope (K := F) (fun z => ∃ t j a,
        ((0 : Fin l → Unit ⊕ (Option (Fin dim) × ρ) →
          MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) t j).coeff a = z) G := by
      obtain ⟨f,g,hf,hg,_,_,cost⟩ := hw
      refine ⟨f,g,hf,hg,?_,?_,cost⟩
      · rintro v _ ⟨t,i,a,rfl⟩
        simp only [Pi.zero_apply, coeff_zero, map_zero]
        exact (Real.exp_pos _).le
      · rintro v _ ⟨t,i,a,rfl⟩
        simp only [Pi.zero_apply, coeff_zero, map_zero, norm_zero]
        exact (Real.exp_pos _).le
    exact mixedDiscArch e h q A J 0 d b H G B hd (by simp) hc hw0 hpA
      (by intros; simp; positivity) hG hB ψ 0 (by intros; simp; positivity)
      0 mixedZeroCoord u j m

end
end Q484.Mixed
