import Q484.SignedFull.MarkedFamilyCorrection
import Q484.HeightFull.ReceiveSignedSite
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix NumberField Q484.Tensor
noncomputable section
variable {I J F V : Type} [Field F] [NumberField F]
variable (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

theorem cm_chart_clear_substitution (D : MvPolynomial V F) {d : ℕ} (hd : clearsGrid d D) :
    clearsGrid d (rename id (chartSubstitution row col scale u D)) := by
  rw [rename_id,AlgHom.id_apply]
  let φ := algebraMap (𝓞 F) F
  let Z := chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u
  let Z₀ := chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) (𝓞 F)) ∘ u
  have commute (b : MvPolynomial V (𝓞 F)) :
      aeval Z (MvPolynomial.map φ b) = MvPolynomial.map φ (aeval Z₀ b) := by
    induction b using MvPolynomial.induction_on with
    | C a => simp [aeval_C]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_X,map_mul,aeval_X,hp,map_mul,aeval_X,map_mul]
      congr 1
      unfold Z Z₀
      simp only [Function.comp_apply,chartArgument_map]
      congr 1
      funext j
      exact (map_X φ j).symm
  obtain ⟨b,hb⟩ := hd
  refine ⟨aeval Z₀ b,?_⟩
  change C (d : F) * aeval Z D = MvPolynomial.map φ (aeval Z₀ b)
  rw [← commute]
  change _ = aeval Z (MvPolynomial.map (algebraMap (𝓞 F) F) b)
  rw [← hb,map_mul,aeval_C]
  rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {X₀ : Type} [Fintype X₀] [DecidableEq X₀]

theorem cm_signed_shift_error (r : ℕ) {L : ℕ} (x : MarkParam I J → Fin L)
    (σ : F →+* ℂ) (raw : Matrix X₀ X₀ (MvPolynomial V F))
    (corr lift : Matrix X₀ X₀ F) (err : Matrix X₀ X₀ ℂ)
    {δ : ℝ} (he : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ δ) (i j : X₀)
    (M : Word I J r → ℂ) {gap : ℝ}
    (model : ‖((signedLeft row col scale u x σ raw - err) * corr.map σ + lift.map σ) i j -
      ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ gap) :
    let D := raw * corr.map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)
    let φ := σ.comp (eval (fun j => gridNode F (x j)))
    ‖φ (rename id (chartSubstitution row col scale u (D i j))) -
      ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤
        δ * ∑ k, ‖σ (corr k j)‖ + gap := by
  intro D φ
  rw [rename_id,AlgHom.id_apply]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (signedSite_shift row col scale u x σ raw corr lift err he i j) model)

end
end Q484.HeightGrid
