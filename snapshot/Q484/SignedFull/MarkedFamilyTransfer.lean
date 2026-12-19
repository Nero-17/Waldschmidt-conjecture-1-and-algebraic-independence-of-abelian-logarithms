import Q484.SignedFull.MarkedFamilyCorrection
import Q484.Criterion.RegisterModel
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix NumberField
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Spectral
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {Core Rep : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
variable {h m₀ N₂ s₀ copies digits width : ℕ} {entryCap weight tol tolerance : ℝ}
local notation "Domain" => sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
local notation "Range₀" => sliceEndpoint h m₀ N₂ s₀

set_option maxHeartbeats 2200000 in
theorem cm_register_corrected (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hu : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (P T : Domain → Range₀ → Word I J r → MvPolynomial (MarkParam I J) F)
    (D : Domain → Range₀ → MvPolynomial (MarkParam I J) F)
    (corr : ∀ l k, P l k = chartWords r id (D l k) (T l k))
    (M : Domain → Range₀ → Word I J r → ℂ) :
    let φ := σ.toRingHom.comp (eval (fun j => gridNode F (i j)))
    let Y₀ := tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) n hn Ω U hu)⁻¹) y
    (∀ l k, ∃ δ ε : ℝ,
      ‖φ (D l k) - ∑ w, M l k w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ ∧
      ∑ w, ‖M l k w - φ (T l k w)‖ ≤ ε ∧
      ε * ‖Y₀‖ + (δ + ε) * ‖Y₀ (fun _ => .scalar)‖ + tol ≤ tolerance) →
    RegisterModel Core Rep h m₀ N₂ s₀ copies digits width entryCap weight tol
      (Matrix.of fun l k => ∑ w, M l k w * Y₀ w) →
    RegisterModel Core Rep h m₀ N₂ s₀ copies digits width entryCap weight tolerance
      (Matrix.of fun l k => correctedSite row col r a σ U n hn Ω hu i (P l k) y) := by
  intro φ Y₀ bounds model
  obtain ⟨blocks,change,right,left,raw,h₁,h₂,h₃,h₄,h₅,he,hm⟩ := model
  refine ⟨blocks,change,right,left,raw,h₁,h₂,h₃,h₄,h₅,?_,hm⟩
  intro l k
  obtain ⟨δ,ε,hδ,hε,small⟩ := bounds l k
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ?_ (he l k)).trans small)
  rw [Matrix.of_apply,corr]
  exact cm_chart_error r id (D l k) (T l k) φ (M l k) Y₀
    (by rw [rename_id,AlgHom.id_apply]; exact hδ) hε le_rfl
end
end Q484.HeightGrid
