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

def trueVectorArchBound (I : Type) [Fintype I] (l J d b : ℕ) (H G B : ℝ) : ℝ :=
  Real.exp (max 0 (zeroWordHeight I l J d b H G) + B * ((d+J*b : ℕ) : ℝ) +
    Real.log ((((d+J*b : ℕ):ℝ)+1)^Fintype.card I))

theorem trueVectorArchAt {I F U : Type} [Fintype I] [Field F] [NumberField F] {l : ℕ}
    (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (J d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (φ : F →+* ℂ) t j m, ‖φ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (v : InfinitePlace F) (x : I → F)
    (hx : ∀ i, ‖v.embedding (x i)‖ ≤ Real.exp B)
    (a : I → (Fin l → ℕ) → F)
    (ha : ∀ i, algebraicJet (fun t => zeroWordD W t) (aeval x) (X i) = a i)
    (u : U) (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) :
    ‖v.embedding (letterCoeff (q u) a j)‖ ≤ trueVectorArchBound I l J d b H G B := by
  obtain ⟨P,hdeg,_,hmax,run⟩ := zeroWordSectionArch W q J d b H G hd he hc hw hpA hwA hG
  let M := zeroWordHeight I l J d b H G
  exact zeroArchCap (P u) (d+J*b) (max 0 M) B (hdeg u)
    (fun φ t m => (hmax φ u t m).trans (Real.exp_le_exp.mpr (le_max_right 0 M)))
    (le_max_left _ _) hB v x hx _ (.inr ⟨⟨j,(mem_discIndices _ _ _).mpr hj⟩, run u _ x a ha⟩)
theorem trueVectorArch {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type}
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    let Y := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock Q label y (i.map e)).1
    ∀ (d b : ℕ) (H G : ℝ) (B : InfinitePlace F → ℝ)
      (bad : InfinitePlace F → Finset (FullGrid (Fin n ⊕ T) N)),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp H) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((W t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → (∀ v, 0 ≤ B v) →
    (∀ v y, y ∉ bad v → ∀ (hy : mixedKeep C (Y y)) i t,
      ‖v.embedding (sectionValue C.U (C.coord t) (Y y i).toMul.left (hy i))‖ ≤ Real.exp (B v)) →
    ∀ v u y, y ∉ bad v → ∀ j, (∑ i, j i) ≤ J →
      ‖v.embedding (letterCoeff (q u) (mixedCoordinates e h C (fun i => D i)
        ((y.1.val : F) / N) (Y y)) j)‖ ≤
        trueVectorArchBound (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H G (B v) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W Y d b H G B bad hd he hc hw hpA hwA hG hB hY v u y hgood j hj
  let x := (y.1.val : F) / N
  by_cases hy : mixedKeep C (Y y)
  · have ht (i) : ‖v.embedding (mixedTuple C x (Y y) hy i)‖ ≤ Real.exp (B v) := by
      rcases i with ⟨⟩ | ⟨i,t⟩
      · change ‖v.embedding x‖ ≤ _
        simp only [x,map_div₀,map_natCast,norm_div,Complex.norm_natCast]
        exact (div_le_one_of_le₀ (by exact_mod_cast y.1.isLt.le) (by positivity)).trans
          (Real.one_le_exp_iff.mpr (hB v))
      · exact hY v y hgood hy i t
    exact trueVectorArchAt W q J d b H G (B v) hd he hc hw hpA hwA hG (hB v) v
      (mixedTuple C x (Y y) hy) ht _ (mixedCoordJet e h C D P hp x (Y y) hy) u j hj
  · rw [mixedCoordinates, dite_eq_right hy]
    have hw0 : jointEnvelope (K := F) (fun z => ∃ t j a,
        ((0 : Fin l → Unit ⊕ (Option (Fin dim) × ρ) →
          MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) t j).coeff a = z) G := by
      obtain ⟨f,g,hf,hg,_,_,cost⟩ := hw
      refine ⟨f,g,hf,hg,?_,?_,cost⟩
      · rintro v _ ⟨t,i,a,rfl⟩
        simp <;> positivity
      · rintro v _ ⟨t,i,a,rfl⟩
        simp <;> positivity
    exact trueVectorArchAt 0 q J d b H G (B v) hd (by simp) hc hw0 hpA
      (by intros; simp; positivity) hG (hB v) v 0 (by intros; simp; positivity)
      0 trueZeroCoord u j hj

#print axioms trueVectorArch
end
end Q484.Mixed
