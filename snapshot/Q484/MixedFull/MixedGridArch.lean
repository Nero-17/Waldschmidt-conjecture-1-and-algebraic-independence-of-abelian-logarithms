import Q484.MixedFull.MixedCoordJet
import Q484.PositiveSection.ZeroArchCap
import Q484.PositiveSection.ZeroWordPresentationMax
import Q484.PositiveSection.ZeroSpecializeArch
import Q484.Local.DiscParameterDegree

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def mixedGridArchBound (ρ : Type) [Fintype ρ] (dim l A J d b : ℕ) (H G B : ℝ) : ℝ :=
  let D := A+J+(d+(A+J)*b)
  let M := zeroDiscHeight ρ dim l A J
    (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G)
  (((2 * (A+J) + A : ℕ) : ℝ)+1)^Fintype.card (Fin dim ⊕ (Fin dim × Fin dim)) *
    Real.exp (max 0 M + B * D + Real.log (((D:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))))

theorem mixedDiscArch {dim n l : ℕ} {T ρ U F : Type} [Field F] [NumberField F] [Fintype ρ]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (A J : ℕ)
    (W : Fin l → (Unit ⊕ (Option (Fin dim) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (ψ : F →+* ℂ)
    (x : Unit ⊕ (Option (Fin dim) × ρ) → F)
    (hx : ∀ i, ‖ψ (x i)‖ ≤ Real.exp B)
    (a : Unit ⊕ (Option (Fin dim) × ρ) → (Fin l → ℕ) → F)
    (ha : ∀ i, algebraicJet (fun t => zeroWordD W t) (aeval x) (X i) = a i)
    (u : U) (j : Fin l → ℕ) (m : (Fin n ⊕ T) →₀ ℕ) :
    ‖ψ ((mixedDiscJet e h (x (.inl ())) A J (letterCoeff (q u) a) j).coeff m)‖ ≤
      mixedGridArchBound ρ dim l A J d b H G B := by
  let D := A+J+(d+(A+J)*b)
  let M := zeroDiscHeight ρ dim l A J
    (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G)
  obtain ⟨P,hdeg,hcost,hmax,run⟩ := zeroWordSectionArch W q (A+J) d b H G hd he hc hw hpA hwA hG
  obtain ⟨W₁,hw₁,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg',_⟩ := zeroDiscCost h A J Sum.inl P _ _ _ hdeg hcost W₁ hw₁ hwdeg hwcost
  let R := fun t : U × ((Fin l → ℕ) × ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ)) =>
    zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
  have cap := zeroArchCap R D (max 0 M) B hdeg'
    (fun φ t c => (zeroDiscArch h A J P _ hmax φ t c).trans
      (Real.exp_le_exp.mpr (le_max_right 0 M))) (le_max_left _ _) hB (InfinitePlace.mk ψ) x
    (by intro i; rw [InfinitePlace.norm_embedding_eq]; exact hx i)
  let p := discJet h (x (.inl ())) A J (letterCoeff (q u) a) j
  have bound (c) := cap (p.coeff c) (.inr ⟨(u,j,c),zeroDiscEval h A J Sum.inl (P u) j c x
    (letterCoeff (q u) a) (fun k => run u k x a ha)⟩)
  unfold mixedDiscJet
  by_cases hz : (rename e (zeroSpecialize p)).coeff m = 0
  · change ‖ψ ((rename e (zeroSpecialize p)).coeff m)‖ ≤ _
    rw [hz,map_zero,norm_zero]
    unfold mixedGridArchBound
    dsimp only
    positivity
  obtain ⟨c,rfl,_⟩ := coeff_rename_ne_zero e (zeroSpecialize p) m hz
  rw [coeff_rename_mapDomain e e.injective]
  unfold mixedGridArchBound
  refine zeroSpecializeArch ψ p _ _ (discParameterDegree h _ _ _ _ _) (Real.exp_pos _).le ?_ c
  intro i
  have hi := bound i
  rw [InfinitePlace.norm_embedding_eq] at hi
  exact hi

end
end Q484.Mixed
