import Q484.SingleCrystal.ChainTorusWindow
import Q484.SingleCrystal.ChainVectorReceiveDouble
import Q484.SingleCrystal.ChainNodeRealFromPrices
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype

open Q484.Height.SigmaPeriods
theorem chainNodeReceiveTorus {K : Type} [Field K] [NumberField K]
    (g₂ g₃ : Bool → K) (p : ℕ) (D H : ℝ)
    {F L Z A₀ A₁ : Type} [Field F] [NumberField F]
    [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)

    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j)
    {W : WeierstrassCurve.Affine F}
    (j : (markedShort (g₂ true) (g₃ true)).Point →+ W.Point) (φ : A₁ →+ W.Point)
    (cover : ∀ a, j a ∈ Set.range φ) (coord : ∀ a, markedX (φ a) = markedX (φ₁ a))
    (q : ∀ i, WindowLabels i → (markedShort (g₂ true) (g₃ true)).Point)
    (he : ∀ i k, φ (mark i k) = j (q i k))
    (win : ∀ i, WindowLabels i → Fin 3 → (markedShort (g₂ true) (g₃ true)).Point)
    (par : ∀ v i k, ‖σ v (gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i k)))‖ ≤ exp H ∧
      ‖(σ v (gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i k))))⁻¹‖ ≤ exp H) :
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)

    let blockMap := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (v : ↥recv) (y : Multiplicative (Fin d → ZMod N)),
      let row := hpOrbitInput Q basis β₁ idx y
      let tor' := hpMarkedTor pr κ sec hsec (fun i k => lift i k) row.1 row.2.1 row.2.2
      Good (fun i => base i row.2.1) mark → ∀ i k,
      (∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k),
        φ (base i row.2.1)+w ≠ 0 → ‖emb v (markedX (φ (base i row.2.1)+w))‖ ≤ (p:ℝ)^12) →
      ‖emb v (tor' (.inl i) k)‖ ≤ Real.exp (66*D)*(p:ℝ)^84 ∧
        ‖(emb v (tor' (.inl i) k))⁻¹‖ ≤ Real.exp (66*D)*(p:ℝ)^84) →
    ∃ bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v b r, (bad v b r).card ≤ 15 * ∑ i, Fintype.card (WindowLabels i)) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ∀ k, ‖emb v ((a y).Y i k)‖ ≤ exp (H+66*D+84*log p) ∧
          ‖emb v (((a y).Y i k)⁻¹)‖ ≤ exp (H+66*D+84*log p) := by
  intro tor recv emb blockMap ok a run
  let z := fun y : Fin d → ZMod N => curveModelMarked N P₀ (curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)).1
  let row := fun y : Fin d → ZMod N => hpOrbitInput Q basis β₁ idx (.ofAdd y)
  have hz (y) : z y = (row y).2.1 := by
    let t := (columnSplit I N (y ∘ idx.symm)).1
    exact curveModelMarked_coordinates P₀ Q hQ t.1 (basis.symm t.2)
  let torVal := fun y i k => (markedCoordinate (pr i k) (κ i k) (sec i k) (hsec i k) (lift i k (z y)) : F)
  let f := fun v => (emb v).toRingHom
  obtain ⟨aux,works⟩ := chainTorusWindow j φ cover φ₁ coord q mark he win f p D ok
    (fun y i => base i (z y)) torVal (by
      intro v y hy i k hw
      have good : Good (fun i => base i (z y)) mark := hy.1
      unfold torVal
      rw [hz y] at good hw ⊢
      exact run v (.ofAdd y) good i k hw)
  refine chainTorusReceive idx p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (fun v => a1 true _) (fun v => a2 true _) (fun v => a3 true _) (fun v => a4 true _)
    (fun v => a6 true _) cop β₁ (fun y i => base i (z y)) (fun i r => r.val • base i Q)
    (fun _ => Equiv.neg _) (fun y i => curveBoxDecode_marked P₀ Q hQ idx basis β₀ β₁ base proj y i)
    mark aux ok a torVal (fun _ _ _ _ => rfl) blockMap (fun _ => rfl) D H
    (fun v => par ((receivingIndex F place).symm v)) works
#print axioms chainNodeReceiveTorus
end Q484.JointCrystal
