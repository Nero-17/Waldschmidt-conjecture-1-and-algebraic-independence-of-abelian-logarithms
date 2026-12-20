import Q484.SingleCrystal.ChainWindowTowerChart

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open scoped Classical Matrix
attribute [local instance] modeLabelsFintype
variable {I : Type} [Fintype I] [LinearOrder I]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

noncomputable def entry75TowerChart
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (fw : ∀ i, WindowFW (charts i) (periods i) (Λ i) (quasi i) i)
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : Ω₀.det = modeTau) (h₁ : Ω₁.det = modeTau)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω₁ i = twistPeriods (Λ i) (quasi i))
    {G₀ G₁ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    (exp₀ : ℂ →+ G₀) (exp₁ : ℂ →+ G₁)
    (Λ₀ Λ₁ : ℤ × ℤ →+ ℂ)
    (exact₀ : ∀ z, exp₀ z = 0 ↔ ∃ k, Λ₀ k = z)
    (exact₁ : ∀ z, exp₁ z = 0 ↔ ∃ k, Λ₁ k = z)
    (per₀ : ∀ j, Λ (.inr (false,j)) = Λ₀)
    (per₁ : ∀ j, Λ (.inr (true,j)) = Λ₁)
    (perm : ∀ i, Λ (.inl i) = Λ₁)
    (marks : I → G₁) (ind : LinearIndependent ℤ marks)
    (hp : ∀ i (j : upperMarks i), marks j.val = exp₁ ((charts (.inl i)).q (.inl i) j)) :
    WindowTowerChart (G₀ × G₁) I := by
  let π : Idx → ℂ →+ G₀ × G₁ :=
    Sum.elim (fun _ => (0 : ℂ →+ G₀).prod exp₁)
      (fun a => if a.1 then (0 : ℂ →+ G₀).prod exp₁ else exp₀.prod 0)
  refine ⟨charts,Ω₀,Ω₁,h₀,h₁,Λ,quasi,periods,π,fw,blocks,?_,?_⟩
  · intro i k
    rw [← (fw i).period_eq k]
    rcases i with i | ⟨_|_,j⟩
    · rw [perm]
      exact Prod.ext rfl ((exact₁ _).mpr ⟨k,rfl⟩)
    · rw [per₀]
      exact Prod.ext ((exact₀ _).mpr ⟨k,rfl⟩) rfl
    · rw [per₁]
      exact Prod.ext rfl ((exact₁ _).mpr ⟨k,rfl⟩)
  · exact chainWindowMarkedFree charts π marks ind (fun _ => AddMonoidHom.snd G₀ G₁)
      (fun i j => (hp i j).symm)

#print axioms entry75TowerChart
end Q484.JointCrystal
