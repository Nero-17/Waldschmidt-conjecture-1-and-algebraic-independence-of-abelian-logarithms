import Q484.Crystal.ExceptionNeroRatGrid
import Q484.Crystal.ExceptionNeroOrbitRows

namespace Q484.Crystal
open MvPolynomial

variable {I θ : Type} [Fintype I] [Finite θ]

/-- A rational separating functional would give a bounded-degree polynomial
vanishing on the whole product grid, hence on every rational parameter. -/
theorem exceptionNeroOrbitGridSpan (d : ℕ) (nodes : θ → Fin (d+1) ↪ ℚ)
    (ρ : (θ → ℚ) → Module.End ℂ (I → ℂ))
    (P : I → I → MvPolynomial θ ℚ) (deg : ∀ i j, (P i j).totalDegree ≤ d)
    (act : ∀ z x i, ρ z x i = ∑ j, (eval z (P i j) : ℂ) * x j)
    (z : θ → ℚ) :
    ρ z ∈ Submodule.span ℂ (Set.range fun a : θ → Fin (d+1) =>
      ρ (fun t => nodes t (a t))) := by
  classical
  let W := Submodule.span ℂ (Set.range fun a : θ → Fin (d+1) =>
    ρ (fun t => nodes t (a t)))
  change ρ z ∈ W.restrictScalars ℚ
  by_contra hn
  obtain ⟨f,hf,kill⟩ := Submodule.exists_le_ker_of_notMem hn
  let unit : I → I → Module.End ℂ (I → ℂ) := fun i j =>
    (LinearMap.proj j : (I → ℂ) →ₗ[ℂ] ℂ).smulRight (Pi.single i 1)
  have expansion (w : θ → ℚ) :
      ρ w = ∑ i, ∑ j, eval w (P i j) • unit i j := by
    apply LinearMap.ext
    intro x
    funext k
    rw [act]
    simp [unit,LinearMap.sum_apply,Finset.sum_apply,Pi.single_apply,Rat.smul_def,
      mul_ite,ite_mul]
  let Q := ∑ i, ∑ j, P i j * C (f (unit i j))
  have val (w : θ → ℚ) : eval w Q = f (ρ w) := by
    rw [expansion]
    simp only [Q,map_sum,map_mul,eval_C,map_smul,smul_eq_mul]
  have hd : Q.totalDegree ≤ d := by
    apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun i _ => ?_
    apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun j _ => ?_
    apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C,add_zero] using deg i j
  have zero : Q = 0 := by
    refine neroGridZero (fun _ => d) nodes Q
      (fun t => (degreeOf_le_totalDegree _ _).trans hd) ?_
    intro a
    rw [val]
    apply LinearMap.mem_ker.mp
    apply kill
    change ρ (fun t => nodes t (a t)) ∈ W
    exact Submodule.subset_span ⟨a,rfl⟩
  apply hf
  rw [← val,zero,map_zero]

theorem exceptionNeroOrbitGrid (d : ℕ) (nodes : θ → Fin (d+1) ↪ ℚ)
    (ρ : (θ → ℚ) → Module.End ℂ (I → ℂ))
    (P : I → I → MvPolynomial θ ℚ) (deg : ∀ i j, (P i j).totalDegree ≤ d)
    (act : ∀ z x i, ρ z x i = ∑ j, (eval z (P i j) : ℂ) * x j)
    (identity : ∃ u, ρ u = LinearMap.id)
    (products : ∀ u v, ∃ w, ρ w = (ρ u).comp (ρ v)) :
    let grid := fun a : θ → Fin (d+1) => ρ (fun t => nodes t (a t))
    (LinearMap.id : Module.End ℂ (I → ℂ)) ∈ Submodule.span ℂ (Set.range grid) ∧
    ∀ a b, (grid a).comp (grid b) ∈ Submodule.span ℂ (Set.range grid) := by
  intro grid
  have all := exceptionNeroOrbitGridSpan d nodes ρ P deg act
  constructor
  · obtain ⟨u,hu⟩ := identity
    rw [← hu]
    exact all u
  intro a b
  obtain ⟨w,hw⟩ := products (fun t => nodes t (a t)) (fun t => nodes t (b t))
  change (ρ _).comp (ρ _) ∈ _
  rw [← hw]
  exact all w

#print axioms exceptionNeroOrbitGridSpan
#print axioms exceptionNeroOrbitGrid
end Q484.Crystal
