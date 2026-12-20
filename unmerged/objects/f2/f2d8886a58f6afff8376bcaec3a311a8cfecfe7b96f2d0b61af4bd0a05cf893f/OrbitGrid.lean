import Q484.SignedFull.OrbitFrequency
import Q484.SignedFull.GridCorrection

namespace Q484.Signed
open Q484.Mixed Q484.MovingCompare Q484.Tensor Q484.Upper Q484.Compression Q484.Quant Q484.Spectral
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X Y Ξ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 1600000 in
theorem orbit_from_grid {A I H Label : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] [DecidableEq H] [Nonempty Ξ]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (left corr lift : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (basis : Matrix X Y ℂ) (hcard : Fintype.card X = Fintype.card Y)
    (lab : Y → Label) (U V size δ W C : ℝ) (hsize : 1 ≤ size) (hδ : 0 ≤ δ)
    (rank price cost : ℕ)
    (box : ∀ a, ∃ (inv : Matrix Y X ℂ) (err : Matrix X X ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * ((left a).map (orbitEmbedding τ g) - err) * basis = B + Z ∧
      (∀ i j, lab i ≠ lab j → B i j = 0) ∧ Z.rank ≤ price ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ δ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W)
    (hs : ∀ a i j, ‖orbitEmbedding τ g (left a i j)‖ ≤ size)
    (hl : ∀ a, (1-corr a).rank + (lift a).rank ≤ rank)
    (inc : Matrix ((H × A) × I) Y ℂ) (proj : Matrix Y ((H × A) × I) ℂ)
    (hproj : proj * inc = 1)
    (hU : ∀ inv : Matrix Y X ℂ, inv * basis = 1 → ∀ i j, ‖(inc * inv) i j‖ ≤ U)
    (hV : ∀ i j, ‖(basis * proj) i j‖ ≤ V)
    (compress : ∀ B : Matrix Y Y ℂ, (∀ i j, lab i ≠ lab j → B i j = 0) →
      (∀ i j, ‖B i j‖ ≤ W) → ∃ model : A → Matrix H H ℂ,
      (inc * B * proj - repeatedBlock I (Matrix.blockDiagonal model)).rank ≤ cost ∧
      ∀ b i j, ‖model b i j‖ ≤ C) :
    ∃ v : OrbitLetters τ g x (fun a => left a * corr a + lift a) digits,
      Fintype.card v.A = Fintype.card A ∧ Fintype.card v.I = Fintype.card I ∧
      Fintype.card v.H = Fintype.card H ∧ v.U = U ∧ v.V = V ∧
      v.digitSize = size+δ ∧ v.digitError = δ ∧ v.matrixSize = C ∧
      (∀ a, (v.error a).rank ≤ rank) ∧ (∀ a, v.cost a = cost + price) := by
  choose inv err B Z hi cut diag hz he hb using box
  let a₀ : Ξ := Classical.choice ‹Nonempty Ξ›
  obtain ⟨back,unique⟩ := gridInverse_unique hcard (hi a₀)
  have hcomp (a : Ξ) := compress (B a) (diag a)
    (fun i j => (operator_entry (B a) i j).trans (hb a))
  choose model hcost hm using hcomp
  let raw := fun a => left a * corr a + lift a
  obtain ⟨low,split⟩ := gridLetter_split (orbitEmbedding τ g).toRingHom raw left corr lift err
    (fun _ => rfl)
  have eq (a : Ξ) : (raw a).map (orbitEmbedding τ g) - low a =
      (left a).map (orbitEmbedding τ g) := by
    have h : (raw a).map (orbitEmbedding τ g) =
      ((left a).map (orbitEmbedding τ g) - err a) + low a + err a := (split a).1
    rw [h]
    abel
  refine orbit_from_frequency τ g x raw digits basis (inv a₀) back inc proj hproj
    B Z err low model U V size δ C hsize hδ (hU _ (hi a₀)) hV rank price cost ?_
    he ?_ (fun a => (split a).2.trans (hl a)) hz hcost hm
  · intro a
    rw [eq, ← unique (inv a) (hi a)]
    exact cut a
  · intro a i j
    rw [eq]
    exact hs a i j
end
end Q484.Signed

