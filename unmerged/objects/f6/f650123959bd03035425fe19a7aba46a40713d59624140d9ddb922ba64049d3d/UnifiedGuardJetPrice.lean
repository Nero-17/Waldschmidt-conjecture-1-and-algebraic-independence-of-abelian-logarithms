import Q484.SignedDirection.UnifiedGuardExpand
import Q484.SignedDirection.UnifiedGuardBaseDen
import Q484.Local.LiftEnvelope
namespace Q484.HeightGrid
open Q484.Height Q484.Local Q484.Smooth Q484.Mixed Q484.PositiveSection NumberField MvPolynomial Q484.Readout
open scoped NumberField Classical
variable {K F P U : Type} [Fintype P] [Field K] [NumberField K] [Field F] [NumberField F]
set_option maxHeartbeats 1800000
theorem guardJetPrice {n : ℕ} (den : Unit → P)
    (φ : K →+* F) (W : Fin n → Unit × P → MvPolynomial (Unit × P) K)
    (q : U → MvPolynomial (Unit × P) K)
    (J d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := K) (fun z => ∃ u j, (q u).coeff j = z) H)
    (hw : jointEnvelope (K := K) (fun z => ∃ i j a, (W i j).coeff a = z) G)
    (hpA : ∀ (ψ : K →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : K →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) :
    let L := zeroWordHeight (Unit × P) n J d e H G
    let D := d + J*e
    let support := fun u k => (mixedJetPoly W q u k).support
    let coeff := fun u k t => φ ((mixedJetPoly W q u k).coeff t)
    ∃ a : ℕ, 0 < a ∧ Real.log (a:ℝ) ≤ L * Module.finrank ℚ K ∧
      (∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, IdealClears (Ideal.span {(a : 𝓞 F)}) (coeff u k t)) ∧
      (∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (guardWord den t).length ≤ D+1) ∧
      (∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) ≤ ((D:ℝ)+1)^Fintype.card (Unit × P)) ∧
      (∀ (τ : F →+* ℂ) u k, (∑ j, k j) ≤ J → ∀ t, ‖τ (coeff u k t)‖ ≤ Real.exp L) ∧
      jointEnvelope (K:=F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ t ∈ support u k, coeff u k t = z)
        (Real.log (a:ℝ) + Real.log (max 1 (Real.exp L))) := by
  intro L D support coeff
  obtain ⟨a,ha,hlog,hc⟩ := guardJetDen φ W q J d e H G hd he hq hw
  have deg := (mixedJetPoly_cost W q J d e H G hd he hq hw).1
  let V := fun (m : ℕ) (a : Fin m → Fin n) (t : U) =>
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q t)
  obtain ⟨_,arch⟩ := zeroJetDerivativeArch W q J d e H G hd he hpA hwA hG
  have ht (τ : F →+* ℂ) (u : U) (k : Fin n → ℕ) (hk : (∑ j, k j) ≤ J) (t) :
      ‖τ (coeff u k t)‖ ≤ Real.exp L :=
    zeroWordSumArch V J _ arch (τ.comp φ) u ⟨k,(mem_discIndices _ _ _).mpr hk⟩ t
  refine ⟨a,ha,hlog,fun u k hk t _ => hc u k hk t,?_,?_,ht,?_⟩
  · intro u k hk t ht'
    rw [guardWord_length]
    exact Nat.add_le_add_right ((le_totalDegree ht').trans (deg u ⟨k,(mem_discIndices _ _ _).mpr hk⟩)) _
  · intro u k hk
    exact_mod_cast Q484.Tensor.joint_support_card (mixedJetPoly W q u k)
      (deg u ⟨k,(mem_discIndices _ _ _).mpr hk⟩)
  · apply principal_joint_envelope _ _ ha.ne'
    · rintro _ ⟨u,k,hk,t,_,rfl⟩
      exact hc u k hk t
    · rintro _ ⟨u,k,hk,t,_,rfl⟩ τ
      exact ht τ u k hk t
#print axioms guardJetPrice
end Q484.HeightGrid
