import Q484.HeightComplex.GridNodeMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Tensor Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
variable {F A X Ξ Y I J V W : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
  {m s r : ℕ}
set_option maxHeartbeats 2000000

theorem gridNodeRowWord (σ : F →ₐ[ℚ] ℂ)
    (letters : Ξ → Matrix X X (MvPolynomial A F)) (l : List Ξ)
    (R : Ξ → ℝ) (hr : ∀ t, 0 ≤ R t)
    (hp : ∀ t x, ∑ y, nodeMass σ 1 (letters t x y) ≤ R t) (x : X) :
    ∑ y, nodeMass σ 1 ((l.map letters).prod x y) ≤ (l.map R).prod := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply]
    have zero : nodeMass σ 1 (0 : MvPolynomial A F) = 0 := by simp [nodeMass]
    simp only [apply_ite (nodeMass σ 1),zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [gridNodeSimplex,map_one]
    exact simplexMass_one
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    have hn : 0 ≤ (l.map R).prod := List.prod_nonneg fun _ ht => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
      exact hr t
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp a x) hn)
    rw [Finset.sum_mul]
    refine le_trans (b := ∑ y, ∑ z, nodeMass σ 1 (letters a x z) *
      nodeMass σ 1 ((l.map letters).prod z y)) ?_ ?_
    · refine Finset.sum_le_sum fun y _ => ?_
      rw [gridNodeSimplex,map_sum]
      refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [← gridNodeSimplex]
      exact gridNodeMul _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ih z) (nodeMass_pos₀ _ _ _)

theorem sampled_row_mass (σ : F →ₐ[ℚ] ℂ)
    (letters : Ξ → Matrix X X (MvPolynomial A F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (R : Ξ → ℝ) (hr : ∀ t, 0 ≤ R t)
    (hp : ∀ t x, ∑ y, nodeMass σ 1 (letters t x y) ≤ R t) (t : Fin (m*s) × Bool) (x : X) :
    let op := sampledOps letters digits u
    ∑ y, nodeMass σ 1 (((∑ k ∈ S, (C (w t k) : MvPolynomial A F) • op t k) +
      (c t).map C : Matrix X X (MvPolynomial A F)) x y) ≤
      (∑ k ∈ S, ‖σ (w t k)‖ * ((digits t (u t k)).map R).prod) + ∑ y, ‖σ (c t x y)‖ := by
  intro op
  simp only [Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine le_trans (b := ∑ y, ((∑ k ∈ S, ‖σ (w t k)‖ * nodeMass σ 1 (op t k x y)) +
    ‖σ (c t x y)‖)) (Finset.sum_le_sum fun y _ => ?_) ?_
  · rw [gridNodeSimplex,map_add,map_sum]
    refine (simplexMass_add _ _).trans (add_le_add ?_ ?_)
    · refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← gridNodeSimplex]
      exact (gridNodeMul _ _ _).trans (mul_le_mul_of_nonneg_right (gridNodeConst _ _) (nodeMass_pos₀ _ _ _))
    · rw [← gridNodeSimplex]
      exact gridNodeConst _ _
  · rw [Finset.sum_add_distrib,Finset.sum_comm]
    refine add_le_add ?_ le_rfl
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (gridNodeRowWord σ letters _ R hr hp x) (norm_nonneg _)

theorem sampled_grid_mass [Fintype (Word I J r)] (places : Finset V)
    (letters : ↥places → Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (z : F) (words : W → List (Fin (m*s) × Bool))
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (R : Ξ → ℝ) (hr : ∀ t, 0 ≤ R t) (B : Fin (m*s) × Bool → ℝ)
    {az ao ai H : ℝ}
    (hp : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ R q)
    (hw : ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ S, ‖σ (w t k)‖ * ((digits t (u t k)).map R).prod) + (∑ y, ‖σ (c t x y)‖) ≤ (2:ℝ)^(B t))
    (hz : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (2:ℝ)^az)
    (ho : ∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ b, ∑ x, ‖σ (out b i x)‖) ≤ (2:ℝ)^ao)
    (hi : ∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^ai)
    (hh : ∀ l, az+ao+(((words l).map B).sum+ai) ≤ H) :
    let poly := fun v t => (∑ k ∈ S, (C (w t k) : MvPolynomial (MarkParam I J) F) •
      sampledOps (letters v) digits u t k) + (c t).map C
    let P := gridPolynomial places poly z words out input
    ∀ v ∈ places, ∀ σ i j, ∑ b, nodeMass σ 1 (P v i j b) ≤ (2:ℝ)^H := by
  intro poly P v hv σ i j
  let a : ↥places := ⟨v,hv⟩
  exact gridPolynomialMassBits σ places poly z words out input a i j (hz σ) (ho σ _)
    (fun x => hi σ x j) B (fun t x =>
      (sampled_row_mass σ (letters a) digits u w c S R hr (hp a σ) t x).trans (hw σ t x)) (hh _)

#print axioms sampled_grid_mass
end Q484.Signed.Direct

