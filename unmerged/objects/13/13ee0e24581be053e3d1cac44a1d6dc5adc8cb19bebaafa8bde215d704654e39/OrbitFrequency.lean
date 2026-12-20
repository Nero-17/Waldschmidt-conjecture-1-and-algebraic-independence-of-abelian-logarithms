import Q484.MovingCompare.OrbitSplit
import Q484.MixedFull.RestoreBox

namespace Q484.Signed
open Q484.MovingCompare Q484.Tensor Q484.Upper Q484.Compression Q484.Quant Q484.Spectral
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X Y Ξ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem compressed_rank {D : Type} [Fintype D] [DecidableEq D]
    (basis : Matrix X Y ℂ) (inv : Matrix Y X ℂ)
    (inc : Matrix D Y ℂ) (proj : Matrix Y D ℂ)
    (core : Matrix X X ℂ) (B Z : Matrix Y Y ℂ) (model : Matrix D D ℂ)
    (cut : inv * core * basis = B + Z) :
    ((inc * inv) * core * (basis * proj) - model).rank ≤
      (inc * B * proj - model).rank + Z.rank := by
  have e : (inc * inv) * core * (basis * proj) - model =
      (inc * B * proj - model) + inc * Z * proj := by
    rw [Matrix.mul_assoc inc inv core, ← Matrix.mul_assoc _ basis proj,
      Matrix.mul_assoc inc _ basis, ← Matrix.mul_assoc inv core basis, cut,
      Matrix.mul_add, Matrix.add_mul]
    abel
  rw [e]
  exact (rankSumBound _ _).trans (Nat.add_le_add le_rfl
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))

set_option maxHeartbeats 1200000 in
theorem orbit_from_frequency {A I H : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] [DecidableEq H]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (raw : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (basis : Matrix X Y ℂ) (inv : Matrix Y X ℂ) (hback : basis * inv = 1)
    (inc : Matrix ((H × A) × I) Y ℂ) (proj : Matrix Y ((H × A) × I) ℂ)
    (hproj : proj * inc = 1) (B Z : Ξ → Matrix Y Y ℂ)
    (err low : Ξ → Matrix X X ℂ) (model : Ξ → A → Matrix H H ℂ)
    (U V size δ C : ℝ) (hsize : 1 ≤ size) (hδ : 0 ≤ δ)
    (hU : ∀ i j, ‖(inc * inv) i j‖ ≤ U) (hV : ∀ i j, ‖(basis * proj) i j‖ ≤ V)
    (rank price cost : ℕ)
    (cut : ∀ a, inv * ((raw a).map (orbitEmbedding τ g) - low a - err a) * basis = B a + Z a)
    (he : ∀ a, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (err a)‖ ≤ δ)
    (hs : ∀ a i j, ‖((raw a).map (orbitEmbedding τ g) - low a) i j‖ ≤ size)
    (hl : ∀ a, (low a).rank ≤ rank) (hz : ∀ a, (Z a).rank ≤ price)
    (hc : ∀ a, (inc * B a * proj - repeatedBlock I (Matrix.blockDiagonal (model a))).rank ≤ cost)
    (hm : ∀ a b i j, ‖model a b i j‖ ≤ C) :
    ∃ v : OrbitLetters τ g x raw digits, Fintype.card v.A = Fintype.card A ∧
      Fintype.card v.I = Fintype.card I ∧ Fintype.card v.H = Fintype.card H ∧
      v.U = U ∧ v.V = V ∧ v.digitSize = size+δ ∧ v.digitError = δ ∧ v.matrixSize = C ∧
      (∀ a, (v.error a).rank ≤ rank) ∧ (∀ a, v.cost a = cost + price) := by
  let core := fun a => (raw a).map (orbitEmbedding τ g) - low a - err a
  have hip : basis * proj * (inc * inv) = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc basis proj inc,hproj,Matrix.mul_one,hback]
  let v : OrbitLetters τ g x raw digits :=
    { A := A, I := I, H := H, core := core, error := low, ε := err,
      i := inc * inv, p := basis * proj, hip := hip, M := model, cost := fun _ => cost + price,
      digitSize := size+δ, digitError := δ, matrixSize := C,
      hDigit := hsize.trans (le_add_of_nonneg_right hδ), hError := hδ,
      split := by
        intro t z _ a _
        refine ⟨by unfold core; abel, ?_⟩
        intro i j
        have ha := (Q484.Mixed.operator_entry (err a) i j).trans (he a)
        unfold core
        rw [sub_add_cancel,Matrix.sub_apply ((raw a).map (orbitEmbedding τ g) - low a)]
        exact ⟨(norm_sub_le _ _).trans (add_le_add (hs a i j) ha),
          (hs a i j).trans (le_add_of_nonneg_right hδ),ha⟩
      grid := by
        intro t z _ a _
        exact (compressed_rank basis inv inc proj (core a) (B a) (Z a) _ (cut a)).trans
          (Nat.add_le_add (hc a) (hz a))
      hM := fun _ _ _ a _ => hm a
      U := U, V := V, hU := hU, hV := hV }
  exact ⟨v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hl,fun _ => rfl⟩
end
end Q484.Signed

