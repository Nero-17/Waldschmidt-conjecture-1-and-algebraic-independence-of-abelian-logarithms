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

private theorem trueZeroCoord {l : ℕ} {I F : Type} [Field F] [Fintype I] (j : I) :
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
    (Q : vectorPoints E T F) (J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)
local notation "Y₀" => FullGrid (Fin n ⊕ T) N


def trueVectorTuple (y : Y₀) : (Σ₀) → F :=
  let Y := fun i : Option (Fin dim) => (gridBlock Q label y (i.map e)).1
  if hy : mixedKeep C Y then mixedTuple C ((y.1.val : F) / N) Y hy else 0

def trueVectorCost (ρ : Type) [Fintype ρ] (dim l J d b : ℕ) (H G B : ℝ) :=
  zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H G + B * ((d+J*b : ℕ) : ℝ) +
    Real.log ((((d+J*b : ℕ) : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)))

theorem trueVectorJoint :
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
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple e C label Q y i = z) B) →
    ∀ y : Y₀, jointEnvelope (K := F) (fun z => ∃ u, ∃ j : Fin l → ℕ, (∑ i,j i) ≤ J ∧
      letterCoeff (q u) (mixedCoordinates e h C (fun i => D i) ((y.1.val : F) / N)
        (fun i => (gridBlock Q label y (i.map e)).1)) j = z)
      (trueVectorCost ρ dim l J d b H G B) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hx y
  let Y := fun i : Option (Fin dim) => (gridBlock Q label y (i.map e)).1
  let x := (y.1.val : F) / N
  let W' := if mixedKeep C Y then W else 0
  have he' : ∀ t j, (W' t j).totalDegree ≤ b := by
    unfold W'
    split
    · exact he
    · simp
  have hw' : jointEnvelope (K := F) (fun z => ∃ t j a, (W' t j).coeff a = z) G := by
    unfold W'
    split
    · exact hw
    · apply jointWithZero hw
      rintro _ ⟨t,i,m,rfl⟩
      simp
  let coord := trueVectorTuple e C label Q y
  let jet := mixedCoordinates e h C (fun i => D i) x Y
  have hj : ∀ i, algebraicJet (fun t => zeroWordD W' t) (aeval coord) (X i) = jet i := by
    by_cases hy : mixedKeep C Y
    · have hc' : coord = mixedTuple C x Y hy := by
        change (if ha : mixedKeep C Y then mixedTuple C x Y ha else 0) = _
        rw [dif_pos hy]
      rw [hc',show W' = W from if_pos hy]
      exact mixedCoordJet e h C D P hp x Y hy
    · have hc' : coord = 0 := by
        change (if ha : mixedKeep C Y then mixedTuple C x Y ha else 0) = _
        rw [dif_neg hy]
      rw [hc',show W' = 0 from if_neg hy]
      unfold jet
      rw [mixedCoordinates,dif_neg hy]
      exact trueZeroCoord
  obtain ⟨R,hR,hcR,hr⟩ := zeroWordSection W' q J d b H G hd he' hc hw'
  refine mixedFamilyEval (fun t : U × ↥(discIndices l J) => R t.1 t.2)
    (fun _ : Unit => coord) _ (d+J*b) (zeroWordHeight (Σ₀) l J d b H G) B
    (fun t => hR _ _) (hcR.mono ?_ le_rfl) ((hx y).mono ?_ le_rfl) ?_
  · rintro _ ⟨t,m,rfl⟩
    exact ⟨t.1,t.2,m,rfl⟩
  · rintro _ ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  · rintro _ ⟨u,j,hj',rfl⟩
    let k : ↥(discIndices l J) := ⟨j,(mem_discIndices _ _ _).mpr hj'⟩
    exact ⟨(),(u,k),hr u k coord jet hj⟩

#print axioms trueVectorJoint
end
end Q484.Mixed
