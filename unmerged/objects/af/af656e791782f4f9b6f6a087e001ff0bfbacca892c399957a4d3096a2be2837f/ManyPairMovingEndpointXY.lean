import Q484.JointCrystal.ManyPairEndpointLabel
import Q484.JointCrystal.ManyPairMovingXY
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.HeightFull Q484.Crystal Q484.CrystalFull
open WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {S L F K R G : Type} [Field L] [CharZero L] [Field F] [CharZero F]
  [DecidableEq F] [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K]
  [CommRing R] {N m : ℕ}
  (W : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic]
set_option quotPrecheck false
local notation "D" => (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216))
variable (σ : F →ₐ[L] K) (e : PowerSeries R →+* K)
    (P : G → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N) (z : G) (hz : manyPairValid P z)
    {H : Option S → Type} [∀ i, AddCommGroup (H i)]
    (v : ∀ i, killedBy (N*m) ((W i).baseChange K).Point ≃+ killedBy (N*m) (H i))
include hz in
theorem manyPairMovingEndpointXY (x y : Option S × Fin 2 → PowerSeries R)
    (coords₁ : ∀ j : Option S × Fin 2,
      let T := manyPairEndpointLabel (W j.1) σ (v j.1) (P z j.1 j.2)
      e (x j) = affineCoords ((W j.1).baseChange K) (jetLabelPoint (v j.1) T) false ∧
      e (y j) = affineCoords ((W j.1).baseChange K) (jetLabelPoint (v j.1) T) true) :
    ∀ j : Option S × Fin 2,
      let Q := (entry75ShortBaseChange (W j.1) F).symm (P z j.1 j.2).val
      e (x j) = σ (affineCoords ((W j.1).baseChange F) Q false) ∧
      e (y j) = σ (affineCoords ((W j.1).baseChange F) Q true) := by
  intro j Q
  have h := (manyPairEndpointLabel_spec (W j.1) σ (v j.1) (P z j.1 j.2) (hz _ _)).2.2.2
  exact ⟨(coords₁ j).1.trans (h false), (coords₁ j).2.trans (h true)⟩

include hz in
theorem manyPairMovingEndpointLabels (x y : ∀ i, H i → PowerSeries R)
    (coords : ∀ i (T : H i), (N*m) • T = 0 → T ≠ 0 →
      e (x i T) = affineCoords ((W i).baseChange K) (jetLabelPoint (v i) T) false ∧
      e (y i T) = affineCoords ((W i).baseChange K) (jetLabelPoint (v i) T) true) :
    ∀ j : Option S × Fin 2,
      let T := manyPairEndpointLabel (W j.1) σ (v j.1) (P z j.1 j.2)
      let Q := (entry75ShortBaseChange (W j.1) F).symm (P z j.1 j.2).val
      e (x j.1 T) = σ (affineCoords ((W j.1).baseChange F) Q false) ∧
      e (y j.1 T) = σ (affineCoords ((W j.1).baseChange F) Q true) := by
  apply manyPairMovingEndpointXY W σ e P z hz v
    (fun j => x j.1 (manyPairEndpointLabel (W j.1) σ (v j.1) (P z j.1 j.2)))
    (fun j => y j.1 (manyPairEndpointLabel (W j.1) σ (v j.1) (P z j.1 j.2)))
  intro j T
  have h := manyPairEndpointLabel_spec (W j.1) σ (v j.1) (P z j.1 j.2) (hz _ _)
  exact coords j.1 T (by rw [mul_nsmul,show N • T = 0 from h.1,smul_zero]) h.2.1

#print axioms manyPairMovingEndpointLabels
end Q484.JointCrystal

