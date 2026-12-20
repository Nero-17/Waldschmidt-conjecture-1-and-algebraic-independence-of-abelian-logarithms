import Q484.JointCrystal.PairOrbitReserveN7
import Q484.Upper.RegisterGrid
import Q484.Tensor.UniformGrid

namespace Q484.JointCrystal
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem pairOrbitBudgetN7 {K Ξ X σ D κ W : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ N s n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : RegisterGrid Ξ X D κ W k₃ m J d₀ N full q)
    (Z : Ξ → Matrix X X K) (corr : Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
    (err fee : ℕ)
    (split : ∀ t l, boundedLetter m l →
      let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map ψ = u.U₀ j + L + E ∧
        L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α)
    (hc : ∀ t l, boundedLetter m l → u.cost (encode t l) ≤ fee) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let charge := k * (3 * 2^k) * (err + ((1 - corr).map ψ).rank + (fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a →
    charge ≤ 2^(U^2) →
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ →
    OrbitFiber (m₂:=m) (fun j => Z j * corr) ψ encode Y (Fin a) (Fin r) U r₁ x bound B₁ b₁ α := by
  refine pairOrbitReserveN7 (U:=U) (r₁:=r₁) (x:=x) (a:=a) u Z
    (fun j => Z j * corr) ψ encode hr hbound hB hb hM err fee
    ((1 - corr).map ψ).rank ?_ split hc
  intro t l _
  let j := encode t l
  have eq : (Z j * corr).map ψ - (Z j).map ψ =
      (-(Z j).map ψ) * ((1 - corr).map ψ) := by
    have base : Z j * corr - Z j = (-Z j) * (1 - corr) := by
      rw [neg_mul, mul_sub, mul_one, neg_sub]
    have image := congrArg (fun A : Matrix X X K => A.map ψ) base
    have mulMap (A B : Matrix X X K) :
        (A * B).map ψ = A.map ψ * B.map ψ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have subMap (A B : Matrix X X K) :
        (A - B).map ψ = A.map ψ - B.map ψ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    have negMap : (-Z j).map ψ = -(Z j).map ψ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
    change (Z j * corr - Z j).map ψ = ((-Z j) * (1 - corr)).map ψ at image
    rw [subMap, mulMap (-Z j), negMap] at image
    exact image
  change ((Z j * corr).map ψ - (Z j).map ψ).rank ≤ _
  rw [eq]
  exact Matrix.rank_mul_le_right _ _

#print axioms pairOrbitBudgetN7
end Q484.JointCrystal
