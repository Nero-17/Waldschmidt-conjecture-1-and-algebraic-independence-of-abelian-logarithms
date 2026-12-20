import Q484.SignedDirection.UnifiedGuardLayerPrice
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1600000
variable {K I : Type} [NormedField K] [NumberField K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)
    (β : (Ds true).Point → K) (g₂ : K)
local notation "G" => Multiplicative (Fin d → ZMod N)

noncomputable def guardAtomicCoeff (w : G) (j : ℕ) : CurveBoxBlock I → K :=
  let Z := fun i => curveBoxMarkedPoint (labs true) 0 i (w.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) w.toAdd)
  let scalar := fun i => guardScalar p (markedX (φs true (Z i))) (markedY (φs true (Z i)))
      (β (φs true (Z i))) g₂ (((w.toAdd (idx.symm .scalar)).val:K)/N) j
  let a := fun u b l => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b l))
  Sum.elim scalar (Sum.elim (a (w.toAdd ∘ idx.symm) true) (a (w.toAdd ∘ idx.symm) false))

theorem guardAtomicPrice {V : Type} (ix : I → V) (cut : ℕ)
    (E : Ideal (𝓞 K)) (B : ℝ) (hB : 0 ≤ B) :
    let c := guardAtomicCoeff Ds Bs labs φs idx p β g₂
    let a := entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut
    (∀ w j, j ≤ cut → ∀ l, IdealClears E (c w j l)) →
    (∀ (τ : K →ₐ[ℚ] ℂ) w j, j ≤ cut → ∀ l, ‖τ (c w j l)‖ ≤ B) →
    (∀ w l, gridIdealClear E (a w l)) ∧
    ∀ (τ : K →ₐ[ℚ] ℂ) w l, (a w l).totalDegree ≤ cut ∧ nodeMass τ 1 (a w l) ≤ ((cut:ℝ)+1)*B := by
  intro c a hc ha
  have all (τ : K →ₐ[ℚ] ℂ) (w : G) (l : CurveBoxBlock I) :
      gridIdealClear E (a w l) ∧ (a w l).totalDegree ≤ cut ∧ nodeMass τ 1 (a w l) ≤ ((cut:ℝ)+1)*B := by
    have const (s : CurveBoxBlock I) (he : a w s = C (c w 0 s)) :
        gridIdealClear E (a w s) ∧ (a w s).totalDegree ≤ cut ∧ nodeMass τ 1 (a w s) ≤ ((cut:ℝ)+1)*B := by
      rw [he,totalDegree_C]
      exact ⟨gridIdealClear.of_scalar (hc w 0 (Nat.zero_le _) s),Nat.zero_le _,
        (gridNodeConst _ _).trans ((ha τ w 0 (Nat.zero_le _) s).trans
          (le_mul_of_one_le_left hB (by simp)))⟩
    rcases l with i | (i | i)
    · let z := φs true (curveBoxMarkedPoint (labs true) 0 i (w.toAdd (idx.symm .scalar))
        (curveBoxPair idx (.inl i) w.toAdd))
      exact guardLayerPrice p (markedX z) (markedY z) (β z) g₂ (((w.toAdd (idx.symm .scalar)).val:K)/N)
        (ix i) cut E τ B (fun j hj => hc w j hj (.inl i)) (fun j hj => ha τ w j hj (.inl i))
    · exact const _ rfl
    · exact const _ rfl
  obtain ⟨τ⟩ := (inferInstance : Nonempty (K →ₐ[ℚ] ℂ))
  exact ⟨fun w l => (all τ w l).1,fun σ w l => (all σ w l).2⟩
#print axioms guardAtomicPrice
end Q484.HeightGrid
