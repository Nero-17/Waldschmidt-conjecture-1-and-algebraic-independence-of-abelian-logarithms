import JPTowerRecv

namespace Q484.HeightGrid
open scoped Classical
open MvPolynomial
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed

theorem singleTowerShiftedWindowError {W Ξ B G F V I J : Type} [Field F]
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
    {L : Type} {d n N : ℕ}
    (π : Fin d → Fin n) (y : G → Fin n → ZMod N)
    (shift : W → Equiv.Perm (Fin n → ZMod N))
    (label : Ξ → B → B × G → L)
    (order : ℕ) (jet : Ξ → B → B × G → Fin n → ℕ)
    (deg : ∀ z b j, (∑ t, jet z b j t) ≤ order)
    (coeff : L → (Fin n → ZMod N) → (Fin n → ℕ) → F)
    (symbol : W → L → (Fin d → ZMod N) → ℕ → (Fin n → ℕ) →
      MvPolynomial (MarkParam I J) F)
    (left : ∀ z (i j : B × G), A z i j =
      coeff (label z i.1 j) (y i.2) (jet z i.1 j))
    (right : ∀ v z (i j : B × G), keep v i.2 → ok v i.2 →
      chartSubstitution row col scale idx (op v z i j) =
        symbol v (label z i.1 j) (shift v (y i.2) ∘ π) ⌈41*P⌉₊ (jet z i.1 j))
    (window : ∀ v l g, keep v g → ok v g → ∀ k : Fin n → ℕ, (∑ t, k t) ≤ order →
      ‖σ v (coeff l (y g) k) - eval (x v) (MvPolynomial.map (σ v)
        (symbol v l (shift v (y g) ∘ π) ⌈41*P⌉₊ k))‖ ≤ (2:ℝ)^(-40*P)) :
    let masked := fun v z => Matrix.of fun i j : B × G =>
      if i.2 ∈ chart then (0 : MvPolynomial V F) else op v z i j
    let D := fun v z => (masked v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    ∀ v z (i j : B × G), i.2 ∉ except v →
      ‖(A z).map (σ v) i j - D v z i j‖ ≤ (2:ℝ)^(-40*P) := by
  refine singleTowerMaskedChartError row col scale idx K σ x A op chart except sub keep ok good P ?_
  intro v z i j hk ho
  rw [left z i j, right v z i j hk ho]
  exact window v (label z i.1 j) i.2 hk ho (jet z i.1 j) (deg z i.1 j)

#print axioms singleTowerShiftedWindowError
end Q484.HeightGrid
