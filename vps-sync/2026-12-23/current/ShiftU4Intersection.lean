import Mathlib

namespace Q484.ShiftU4
open Module Submodule
noncomputable section
variable {b : ℕ}

def rationalCoordinates (x : Fin b → ℚ) : EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

def realHull (W : Submodule ℚ (Fin b → ℚ)) :=
  span ℝ (rationalCoordinates '' (W : Set (Fin b → ℚ)))

def rationalIntegerPoints (W : Submodule ℚ (Fin b → ℚ)) : Submodule ℤ (Fin b → ℤ) where
  carrier := {z | (fun i => (z i : ℚ)) ∈ W}
  zero_mem' := by simp; exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i => ((x + y) i : ℚ)) ∈ W
    simpa [Pi.add_def] using W.add_mem
      (show (fun i => (x i : ℚ)) ∈ W from hx) (show (fun i => (y i : ℚ)) ∈ W from hy)
  smul_mem' := by
    intro c x hx
    change (fun i => ((c • x) i : ℚ)) ∈ W
    simpa [Pi.smul_def, smul_eq_mul] using W.smul_mem (c : ℚ)
      (show (fun i => (x i : ℚ)) ∈ W from hx)

def realIntegerPoints (W : Submodule ℚ (Fin b → ℚ)) : Submodule ℤ (realHull W) where
  carrier := {x | ∀ i, ∃ z : ℤ, x.val i = (z : ℝ)}
  zero_mem' := by intro i; exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨z,hz⟩ := hx i
    obtain ⟨t,ht⟩ := hy i
    exact ⟨z+t, by change x.val i + y.val i = _; rw [hz, ht, Int.cast_add]⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨z,hz⟩ := hx i
    exact ⟨c*z, by change c • x.val i = _; rw [zsmul_eq_mul,hz,Int.cast_mul]⟩

private theorem extendCoordinates (f : (Fin b → ℚ) →ₗ[ℚ] ℚ) :
    ∃ F : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] ℝ, ∀ x, F (rationalCoordinates x) = (f x : ℝ) := by
  let F : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i * (f (Pi.basisFun ℚ (Fin b) i) : ℝ)
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨F, fun x => ?_⟩
  have h := congrArg f ((Pi.basisFun ℚ (Fin b)).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  change ∑ i, (x i : ℝ) * (f (Pi.basisFun ℚ (Fin b) i) : ℝ) = _
  exact_mod_cast h

theorem rationalCoordinates_mem_iff (W : Submodule ℚ (Fin b → ℚ)) (x : Fin b → ℚ) :
    rationalCoordinates x ∈ realHull W ↔ x ∈ W := by
  refine ⟨fun hx => ?_, fun h => subset_span ⟨x,h,rfl⟩⟩
  by_contra hn
  obtain ⟨f,hf,hW⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨F,hF⟩ := extendCoordinates f
  have hle : realHull W ≤ LinearMap.ker F := by
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change F (rationalCoordinates y) = 0; rw [hF, LinearMap.mem_ker.mp (hW hy), Rat.cast_zero]
  have h := LinearMap.mem_ker.mp (hle hx)
  rw [hF] at h
  exact hf (by exact_mod_cast h)

theorem realHull_finrank (W : Submodule ℚ (Fin b → ℚ)) :
    finrank ℝ (realHull W) = finrank ℚ W := by
  let B := Module.finBasis ℚ W
  let v := fun i => rationalCoordinates (B i).val
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    obtain ⟨f,hf⟩ := LinearMap.exists_extend (B.coord j)
    obtain ⟨F,hF⟩ := extendCoordinates f
    have aux (i) : F (v i) = if i = j then 1 else 0 := by
      change F (rationalCoordinates (B i).val) = _
      rw [hF]
      have e : f (B i).val = B.coord j (B i) := DFunLike.congr_fun hf (B i)
      rw [e]
      by_cases h : i = j
      · subst i; simp [Basis.coord_apply]
      · simp [h, Ne.symm h, Basis.coord_apply, Finsupp.single_apply]
    have h := congrArg F hc
    simpa [map_sum, map_smul, aux] using h
  have he : realHull W = span ℝ (Set.range v) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      let y : W := ⟨x,hx⟩
      have eq : rationalCoordinates x = ∑ i, (B.repr y i : ℝ) • v i := by
        ext k
        have h := congrArg (fun z : W => z.val k) (B.sum_repr y)
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at h
        let p : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] ℝ := (EuclideanSpace.proj k).toLinearMap
        change p (rationalCoordinates x) = p (∑ i, (B.repr y i : ℝ) • v i)
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
        change (y.val k : ℝ) = ∑ i, (B.repr y i : ℝ) * ((B i).val k : ℝ)
        exact_mod_cast h.symm
      rw [eq]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (rationalCoordinates_mem_iff W _).mpr (B i).property
  rw [he, finrank_span_eq_card li, Fintype.card_fin]

theorem integerCoordinateEquiv (W : Submodule ℚ (Fin b → ℚ)) :
    ∃ e : rationalIntegerPoints W ≃ₗ[ℤ] realIntegerPoints W,
      ∀ z i, (e z).val.val i = (z.val i : ℝ) := by
  let f : rationalIntegerPoints W →ₗ[ℤ] realIntegerPoints W :=
    { toFun := fun z =>
        ⟨⟨rationalCoordinates (fun i => (z.val i : ℚ)),
          (rationalCoordinates_mem_iff W _).mpr z.property⟩,
          fun i => ⟨z.val i, by change ((z.val i : ℚ) : ℝ) = _; simp⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        ext i
        change ((((x.val i + y.val i : ℤ) : ℚ)) : ℝ) =
          ((x.val i : ℚ) : ℝ) + ((y.val i : ℚ) : ℝ)
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Subtype.ext
        ext i
        change (((c * x.val i : ℤ) : ℚ) : ℝ) = c • ((x.val i : ℚ) : ℝ)
        simp [zsmul_eq_mul] }
  have hf (z : rationalIntegerPoints W) (i) : (f z).val.val i = (z.val i : ℝ) := by
    change ((z.val i : ℚ) : ℝ) = _
    simp
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      have he := congrArg (fun z : realIntegerPoints W => z.val.val i) h
      simp only [hf] at he
      exact_mod_cast he
    · intro y
      choose z hz using (show ∀ i, ∃ n : ℤ, y.val.val i = (n : ℝ) from y.property)
      have he : rationalCoordinates (fun i => (z i : ℚ)) = y.val.val := by
        ext i
        change ((z i : ℚ) : ℝ) = y.val.val i
        rw [hz]
        simp
      have hm : (fun i => (z i : ℚ)) ∈ W :=
        (rationalCoordinates_mem_iff W _).mp (he.symm ▸ y.val.property)
      exact ⟨⟨z,hm⟩, Subtype.ext (Subtype.ext he)⟩
  exact ⟨LinearEquiv.ofBijective f bij, hf⟩

theorem integerDiscrete (W : Submodule ℚ (Fin b → ℚ)) :
    DiscreteTopology (realIntegerPoints W) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1, one_pos, ?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  apply Subtype.ext
  apply Subtype.ext
  ext i
  obtain ⟨z,hz⟩ := x.property i
  have h : ‖x.val.val i‖ < 1 := (PiLp.norm_apply_le x.val.val i).trans_lt hx
  rw [hz, Real.norm_eq_abs] at h
  have h' : |z| < (1 : ℤ) := by exact_mod_cast h
  obtain ⟨hl,hu⟩ := abs_lt.mp h'
  change x.val.val i = 0
  rw [hz, show z = 0 by omega, Int.cast_zero]

theorem integerFullSpan (W : Submodule ℚ (Fin b → ℚ)) :
    span ℝ (realIntegerPoints W : Set (realHull W)) = ⊤ := by
  let P := span ℝ (realIntegerPoints W : Set (realHull W))
  have hle : realHull W ≤ P.map (realHull W).subtype := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let A : Matrix Unit (Fin b) ℚ := Matrix.of (fun _ i => x i)
    let y : realHull W := ⟨rationalCoordinates x, (rationalCoordinates_mem_iff W x).mpr hx⟩
    have hd : (A.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
    have hy : (A.den : ℝ) • y ∈ realIntegerPoints W := by
      intro i
      refine ⟨A.num () i, ?_⟩
      change (A.den : ℝ) * (x i : ℝ) = _
      have h : (A.num () i : ℚ) / A.den = x i := A.num_div_den () i
      have hq := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp h
      rw [mul_comm]
      exact_mod_cast hq.symm
    have hp : (A.den : ℝ) • y ∈ P := subset_span hy
    have hmem := P.smul_mem (A.den : ℝ)⁻¹ hp
    rw [inv_smul_smul₀ hd] at hmem
    exact ⟨y,hmem,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hle x.property
  have he' : y = x := Subtype.ext he
  exact he' ▸ hy

theorem standardIntersection (W : Submodule ℚ (Fin b → ℚ)) :
    ∃ inst : DiscreteTopology (realIntegerPoints W),
      letI := inst
      IsZLattice ℝ (realIntegerPoints W) ∧
      finrank ℝ (realHull W) = finrank ℚ W ∧
      ∃ e : rationalIntegerPoints W ≃ₗ[ℤ] realIntegerPoints W,
        ∀ z i, (e z).val.val i = (z.val i : ℝ) := by
  letI := integerDiscrete W
  exact ⟨inferInstance, ⟨integerFullSpan W⟩, realHull_finrank W, integerCoordinateEquiv W⟩

#print axioms standardIntersection
end
end Q484.ShiftU4
