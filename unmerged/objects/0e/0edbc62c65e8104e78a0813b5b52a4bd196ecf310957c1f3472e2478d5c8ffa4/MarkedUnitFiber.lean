import Q484.HeightFull.MarkedUnitCover
namespace Q484.Height.MarkedUnit
open NumberField Filter Q484.AddBounds MvPolynomial Real
variable {K L I J A : Type*} [Field K] [NumberField K] [NormedField L]
    [IsUltrametricDist L] [Algebra K L] [Fintype J] [Nonempty J] [Finite A]

noncomputable def fiberCost (g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (b : J → Kˣ) (v : FinitePlace K) :=
  (∑ j, |log (v (b j : K))|) + 2 * cost (fun _ : J × J × J => graphCost g p d v)

theorem fiberCost_cofinite (g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (b : J → Kˣ) : ∀ᶠ v in cofinite, fiberCost g p d b v = 0 := by
  have hu : ∀ j, ∀ᶠ v : FinitePlace K in cofinite, v (b j : K) = 1 :=
    fun j => FinitePlace.hasFiniteMulSupport (b j).ne_zero
  filter_upwards [eventually_all.mpr hu,graphCost_cofinite g p d] with v hv hg
  simp [fiberCost,cost,hv,hg]

theorem fiber_selected {G : Type*} [AddCommGroup G]
    (v : FinitePlace K) (extending : ∀ z : K, ‖algebraMap K L z‖ = v z)
    (f g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (x : G → I → L) (hx : ∀ y i, ‖x y i‖ ≤ 1)
    (bez : ∀ y, ∑ j, aeval (x y) (g j) * aeval (x y) (f j) = 1)
    (u : J → J → J → G → G → Lˣ)
    (rep : ∀ y z (j : Fin 3 → J), let w : Fin 3 → G := ![y,z,y+z]
      let e := u (j 0) (j 1) (j 2) y z
      (∀ i, aeval (x (w i)) (f (j i)) ≠ 0) →
      ∀ b : L, b = ↑e ∨ b = ↑e⁻¹ → ∃ a,
        b = aeval (fun i : Fin 3 × I => x (w i.1) i.2) (p a) *
          (∏ i, (aeval (x (w i)) (f (j i)))⁻¹) ^ d)
    (t : J → G → Lˣ) (Y₀ : G) (b : J → Kˣ)
    (base : ∀ j, aeval (x Y₀) (f j) ≠ 0 → ↑(t j Y₀) = algebraMap K L (b j))
    (law : ∀ y z i j k, aeval (x y) (f i) ≠ 0 → aeval (x z) (f j) ≠ 0 →
      aeval (x (y+z)) (f k) ≠ 0 → t k (y+z) = t i y * t j z * u i j k y z) :
    ∃ chart : G → J, (∀ y, aeval (x y) (f (chart y)) ≠ 0) ∧
      ∀ (Y : G) (N a : ℕ), 0 < N → a ≤ N → N • Y = a • Y₀ →
        |log ‖(t (chart Y) Y : L)‖| ≤ fiberCost g p d b v := by
  obtain ⟨chart,hc,hb⟩ := graph_selected v extending f g p d x hx bez u rep
  refine ⟨chart,hc,?_⟩
  intro Y N a hn ha he
  have h := selected (NumberField.place (RingHom.id L)) chart t u
    (fun _ => graphCost g p d v) (fun y z => law y z _ _ _ (hc _) (hc _) (hc _))
    hb Y Y₀ hn ha he
  change |log ‖(t (chart Y) Y : L)‖| ≤ |log ‖(t (chart Y₀) Y₀ : L)‖| + _ at h
  rw [base _ (hc _),extending] at h
  exact h.trans (add_le_add_left (Finset.single_le_sum
    (f := fun j => |log (v (b j : K))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) _)

theorem dual_transition {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (y t s : Fˣ) (hy : y = t * s) {B D : ℝ}
    (ht : |modulus v t| ≤ B) (hs : |modulus v s| ≤ D) :
    v (y : F) ≤ exp (B+D) ∧ v (↑y⁻¹ : F) ≤ exp (B+D) := by
  apply coordinate_bounds
  rw [hy,modulus_mul]
  exact (abs_add_le _ _).trans (add_le_add ht hs)
omit [IsUltrametricDist L] in
theorem dual_transition_norm (y t s : Lˣ) (hy : y = t * s) {B D : ℝ}
    (ht : |log ‖(t : L)‖| ≤ B) (hs : |log ‖(s : L)‖| ≤ D) :
    ‖(y : L)‖ ≤ exp (B+D) ∧ ‖(↑y⁻¹ : L)‖ ≤ exp (B+D) :=
  dual_transition (NumberField.place (RingHom.id L)) y t s hy ht hs

omit [IsUltrametricDist L] in
theorem fiber_unit (t : Lˣ) {B : ℝ} (ht : |log ‖(t : L)‖| ≤ B) (hb : B = 0) :
    ‖(t : L)‖ = 1 ∧ ‖(↑t⁻¹ : L)‖ = 1 := by
  rw [hb,abs_nonpos_iff] at ht
  have h := Real.exp_log (norm_pos_iff.mpr t.ne_zero)
  rw [ht,exp_zero] at h
  exact ⟨h.symm, by simp [← h]⟩

end Q484.Height.MarkedUnit

