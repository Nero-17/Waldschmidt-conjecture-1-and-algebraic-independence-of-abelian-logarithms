import Q484.MixedFull.JetPolynomialCost
import Q484.MixedFull.TrueVectorArch
import Q484.MixedFull.MixedFamilyEval

namespace Q484.HeightFull
open NumberField MvPolynomial Q484.Local Q484.Mixed Q484.PositiveSection Q484.Readout
open scoped Classical
set_option maxHeartbeats 3200000

variable {I F U : Type} [Fintype I] [Field F] [NumberField F] {n : ℕ}
    (W : Fin n → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (J d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)

include hd he hq hw in
/-- A single row height covers every frequency and all divided derivatives. -/
theorem mixedJetPoly_row (x : I → F) (B : ℝ)
    (hx : jointEnvelope (K := F) (fun z => ∃ i, x i = z) B) :
    jointEnvelope (K := F)
      (fun z => ∃ u k, (∑ i, k i) ≤ J ∧ eval x (mixedJetPoly W q u k) = z)
      (zeroWordHeight I n J d e H G + B * ((d+J*e : ℕ) : ℝ) +
        Real.log ((((d+J*e : ℕ) : ℝ)+1)^Fintype.card I)) := by
  obtain ⟨deg,env⟩ := mixedJetPoly_cost W q J d e H G hd he hq hw
  let P := fun i : U × ↥(discIndices n J) => mixedJetPoly W q i.1 i.2.val
  refine mixedFamilyEval P (fun _ : Unit => x) _ (d+J*e) (zeroWordHeight I n J d e H G)
    B (fun i => deg i.1 i.2) (env.mono ?_ le_rfl) (hx.mono ?_ le_rfl) ?_
  · rintro z ⟨i,m,rfl⟩
    exact ⟨i.1,i.2,m,rfl⟩
  · rintro z ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  · rintro z ⟨u,k,hk,rfl⟩
    exact ⟨(),(u,⟨k,(mem_discIndices _ _ _).mpr hk⟩),rfl⟩

include hd he in
theorem mixedJetPoly_arch
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (B : ℝ) (hB : 0 ≤ B) (v : InfinitePlace F) (x : I → F)
    (hx : ∀ i, ‖v.embedding (x i)‖ ≤ Real.exp B)
    (u : U) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖v.embedding (eval x (mixedJetPoly W q u k))‖ ≤ trueVectorArchBound I n J d e H G B := by
  let V := fun (m : ℕ) (a : Fin m → Fin n) (t : U) =>
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q t)
  obtain ⟨deg,arch⟩ := zeroJetDerivativeArch W q J d e H G hd he hpA hwA hG
  let M := zeroWordHeight I n J d e H G
  exact zeroArchCap (fun a : ↥(discIndices n J) => mixedJetPoly W q u a.val)
    (d+J*e) (max 0 M) B (zeroWordSum_degree V J _ deg u)
    (fun φ a m => (zeroWordSumArch V J _ arch φ u a m).trans (Real.exp_le_exp.mpr (le_max_right 0 M)))
    (le_max_left _ _) hB v x hx _ (.inr ⟨⟨k,(mem_discIndices _ _ _).mpr hk⟩, rfl⟩)

#print axioms mixedJetPoly_row
#print axioms mixedJetPoly_arch
end Q484.HeightFull
