import Q484.MixedFull.MixedGridWordEnvelope
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem mixedZeroCoordForRow {l : ℕ} {I F : Type} [Field F] [Fintype I] (j : I) :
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


variable {n dim l N : ℕ} [NeZero N] {T U : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)
local notation "Y₀" => FullGrid (Fin n ⊕ T) N

theorem mixedGridRowEnvelope :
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
    jointEnvelope (K := F) (fun z => ∃ i, mixedGridTuple e C label y i = z) B →
    jointEnvelope (K := F) (fun z => ∃ u, ∃ j : Fin l → ℕ, (∑ i,j i) ≤ J ∧
      ∃ m, (mixedGridPolynomial e h C (fun i => D i) label y A J (q u) j).coeff m = z)
      (mixedGridWordCost ρ dim l A J d b H G B) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hx
  let Y := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
  let x := (y.1.val : F) / N
  by_cases hy : mixedKeep C Y
  · let coord := fun _ : Unit => mixedTuple C x Y hy
    have hh : jointEnvelope (K := F) (fun z => ∃ v i, coord v i = z) B := by
      refine hx.mono ?_ le_rfl
      rintro _ ⟨v,i,rfl⟩
      refine ⟨i,?_⟩
      change (if ha : mixedKeep C Y then mixedTuple C x Y ha else 0) i = _
      rw [dif_pos hy]
    let jet := fun _ : Unit => mixedCoordinates e h C (fun i => D i) x Y
    have hz := mixedDiscWordEnvelope e h A J q W d b H G B hd he hc hw coord hh jet
      (fun _ => mixedCoordJet e h C D P hp x Y hy)
    refine hz.mono ?_ le_rfl
    rintro _ ⟨u,j,hj,m,rfl⟩
    exact ⟨u,(),j,hj,m,rfl⟩
  · have hw0 : jointEnvelope (K := F) (fun z => ∃ t j a,
        ((0 : Fin l → (Σ₀) → MvPolynomial (Σ₀) F) t j).coeff a = z) G := by
      apply jointWithZero hw
      rintro _ ⟨t,i,m,rfl⟩
      simp
    have hx0 : jointEnvelope (K := F) (fun z => ∃ _y : Unit, ∃ _i : (Σ₀), (0 : F) = z) B := by
      apply jointWithZero hx
      rintro _ ⟨_,_,rfl⟩
      exact Or.inl rfl
    have hh := mixedDiscWordEnvelope e h A J q 0 d b H G B hd (by simp) hc hw0
      (fun _ : Unit => 0) hx0 (fun _ => 0) (fun _ => mixedZeroCoordForRow)
    refine hh.mono ?_ le_rfl
    rintro _ ⟨u,j,hj,m,rfl⟩
    refine ⟨u,(),j,hj,m,?_⟩
    unfold mixedGridPolynomial mixedDiscJet
    rw [mixedCoordinates, dif_neg hy, zeroDiscBad h ((y.1.val : F) / N) 0] <;> rfl

end
end Q484.Mixed
