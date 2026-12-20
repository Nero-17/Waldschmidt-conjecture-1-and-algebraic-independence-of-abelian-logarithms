import Q484.MovingCompare.OrbitBox

namespace Q484.MovingCompare
open Q484.MovingCompare Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

variable {Ξ : Type} {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

noncomputable def OrbitLetters.withLift (v : OrbitLetters τ g x Z digits)
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K) :
    OrbitLetters τ g x (fun a => Z a * corr + lift a) digits := by
  let w := v.correct corr
  refine {w with error := fun a => w.error a + (lift a).map (orbitEmbedding τ g), split := ?_}
  intro t z hz a ha
  obtain ⟨e,h⟩ := w.split t z hz a ha
  refine ⟨?_,h⟩
  have he : (Z a * corr + lift a).map (orbitEmbedding τ g) =
      (Z a * corr).map (orbitEmbedding τ g) + (lift a).map (orbitEmbedding τ g) := by
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  rw [he,e]
  abel

theorem OrbitLetters.withLift_bound (v : OrbitLetters τ g x Z digits)
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K) (a : Ξ) :
    ((v.withLift corr lift).error a).rank ≤
      (v.error a).rank + (1-corr).rank + (lift a).rank := by
  change ((v.correct corr).error a + (lift a).map (orbitEmbedding τ g)).rank ≤ _
  exact (rankSumBound _ _).trans (Nat.add_le_add (v.correct_rank corr a)
    (mapped_rank_le _ (orbitEmbedding τ g).toRingHom))

end Q484.MovingCompare

