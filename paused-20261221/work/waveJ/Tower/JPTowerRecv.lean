import SingleTowerApprox44Masked

namespace Q484.HeightGrid
open scoped Classical
open MvPolynomial Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed

theorem singleTowerMaskedChartError {W Ξ B G F V I J : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (K : W → Type) [∀ v, NormedField (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (A : Ξ → Matrix (B × G) (B × G) F)
    (op : W → Ξ → Matrix (B × G) (B × G) (MvPolynomial V F))
    (chart : Finset G) (except : W → Finset G)
    (sub : ∀ v, chart ⊆ except v)
    (keep ok : W → G → Prop)
    (good : ∀ v y, y ∉ except v → keep v y ∧ ok v y)
    (P : ℝ)
    (window : ∀ v z (i j : B × G), keep v i.2 → ok v i.2 →
      ‖σ v (A z i j) - eval (x v) (MvPolynomial.map (σ v)
        (chartSubstitution row col scale idx (op v z i j)))‖ ≤ (2:ℝ)^(-40*P)) :
    let masked := fun v z => Matrix.of fun i j : B × G =>
      if i.2 ∈ chart then (0 : MvPolynomial V F) else op v z i j
    let D := fun v z => (masked v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    ∀ v z (i j : B × G), i.2 ∉ except v →
      ‖(A z).map (σ v) i j - D v z i j‖ ≤ (2:ℝ)^(-40*P) := by
  intro masked D v z i j hi
  have h : i.2 ∉ chart := fun h => hi (sub v h)
  obtain ⟨hk, ho⟩ := good v i.2 hi
  simpa only [D, masked, Matrix.map_apply, Matrix.of_apply, if_neg h] using
    window v z i j hk ho

#print axioms singleTowerMaskedChartError
end Q484.HeightGrid
