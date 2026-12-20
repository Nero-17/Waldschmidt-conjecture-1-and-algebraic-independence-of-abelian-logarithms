import Q484.CMGrid25.Unified
import Q484.CMGrid25.OrbitTotal

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout
open Q484.Stopping Q484.Criterion Q484.Scales Filter MvPolynomial
open scoped Classical
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem cm_residuals_at_paper_scale (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (x : MarkParam I J → K) (hU : U.det ≠ 0) (p : ℕ) (hp : p.Prime)
    (supply : ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 →
      aeval (projectMarks x) f = 0 → ∀ a : MarkIndex I J → ℤ,
      aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
      (∀ y, continuousRationalFunctional ℂ c (markedSample r U y) =
        U.det ^ r * aeval y f) →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
      let Φ := continuousRationalFunctional ℂ c
      ∃ b k : ℕ, 0 < b ∧ 2 ≤ k ∧ ∀ j q m : ℕ → ℕ,
        let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b t) (stageError d (level b d t)) (j t)
        let P := fun t => primeWindowSet (window b t (j t))
        let W := fun t => markedStage r w (cutoff b t) (stageError d (level b d t)) (j t)
        let scale := fun t => stageSize d (level b d t) (j t)
        (∀ t, NeZero (m t ^ k)) → (∀ t, q t ∣ m t ^ k) →
        (∀ t, ∀ l : ↥(P t), l.val ∣ m t ^ k) →
        PaperScale m (fun t => degree b t (j t)) →
        (∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t) ∧
          m t = sampledIndex (F t) (P t) (q t) ∧
          ConditionedAt (fun _ => Col.scalar) (pureCoordinates (2*r) w) (F t) (P t) p k
            (scale t) (q t)) →
        (∀ᶠ t in atTop, ∀ u h, ∀ y ∈ W t,
          tensorAction (2*r) (markMatrix row col (e:ℂ) (n:ℂ) u h) y ∈ W t) ∧
        ∃ D : ℕ, ∀ᶠ t in atTop, ∃ N, scale t ≤ N ∧ N ≤ 2*scale t ∧
          ∃ L, L ≤ N^D ∧ (W t ⊓ LinearMap.ker Φ.toLinearMap < W t →
            ∀ y : (MarkParam I J → Fin L) → MarkPower I J r,
            (∀ i, y i ∈ W t) → (∀ i, Φ (y i) = 0) →
            (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ (((2:ℝ)^(N^4))⁻¹)) → False)) :
    CMResiduals row col (e:ℂ) (n:ℂ) U v z (projectMarks x) := by
  intro f hf hx a ha r c hc
  obtain ⟨b,k,hb,hk,applyScale⟩ := supply f hf hx a ha r c hc
  let d := Fintype.card (MarkWord I J (2*r))
  let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
  obtain ⟨j,q,m,hnz,hq,hl,scale,late⟩ :=
    orbit_total_sequence r d rfl w hU hb hp (show 0 < k by omega)
  obtain ⟨stable,D,exclude⟩ := applyScale j q m hnz hq hl scale late
  exact ⟨D+1,cm_window_residual row col (e:ℂ) (n:ℂ) U v z f x hx a ha r
    (continuousRationalFunctional ℂ c) b d D hb j (late.mono fun _ h => h.1) stable exclude⟩

end Q484.Signed
