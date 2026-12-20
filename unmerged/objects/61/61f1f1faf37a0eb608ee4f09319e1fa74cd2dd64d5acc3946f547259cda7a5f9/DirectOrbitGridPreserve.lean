import Q484.HeightFull.IntegralGridOrbit

namespace Q484.HeightGrid.Direct
open Q484.MovingCompare Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant
open Q484.Readout Q484.Smooth Q484.Compression NumberField Q484.Crystal
open scoped Classical

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] {event : (K ≃ₐ[F] K) → Prop}
    {u m degree : ℕ} {W R precision : ℝ}

theorem orbit_grid_preserve {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r : ℕ) (p : OrbitStream event u m degree W R precision)
    (idx : Fin (p.n*p.l) × Bool → ℕ → ℤ)
    (wt : Fin (p.n*p.l) × Bool → ℕ → K)
    (c : Fin (p.n*p.l) × Bool → Matrix p.X p.X K)
    (out : Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K)
    (input : Matrix p.X (sliceEndpoint p.H p.n p.N₀ p.l) K)
    (grid : ∀ terms : Word I J r → Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K,
      Nonempty (GridInput p.τ
        (sliceK ((fun t => ∑ k ∈ waveIndices p.x, wt t k • ((p.digits t (idx t k)).map p.Z).prod) + c)
          word (directionEndpoint r (liftEndpoint r out terms)) input ∘
          gridIndex (reverseBitsEquiv (p.n*p.l)) p.dataEquiv) u (W*R)))
    (terms : Word I J r → Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K)
    (htotal : directionEndpoint r terms = out) :
    liftEndpoint r out terms = terms ∧
    Nonempty (GridInput p.τ
      (sliceK (fun t => (∑ j ∈ waveIndices p.x, wt t j • ((p.digits t (idx t j)).map p.Z).prod) + c t)
        word (directionEndpoint r terms) input ∘
        gridIndex (reverseBitsEquiv (p.n*p.l)) p.dataEquiv) u (W*R)) := by
  have he : liftEndpoint r out terms = terms := by
    funext w
    simp [liftEndpoint, htotal]
  refine ⟨he, ?_⟩
  have hg := grid terms
  rw [he] at hg
  exact hg

#print axioms orbit_grid_preserve
end Q484.HeightGrid.Direct
