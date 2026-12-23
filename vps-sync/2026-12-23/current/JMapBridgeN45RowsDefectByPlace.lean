import Q484.Curve.SectionTwelveFiveRows
-- N45Rows → N45 真张成分支：以同一 P 的分块消去亏秩、满张成及零重数假设。周期比较和共轭识别仍由父题处理。
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem n45RowsDefectByPlace [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    (m₀ n₀ : ℕ) (hn : 0 < n₀) (σ₀ : Type*) [Fintype σ₀]
    {D₀ M₀ : Type*} [DivisionRing D₀] [CharZero D₀] [Algebra ℚ D₀] [AddCommGroup M₀]
    [Module ℚ M₀] [Module D₀ M₀] [IsScalarTower ℚ D₀ M₀]
    (P : Basis (Fin m₀) D₀ M₀)
    (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (rat : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat (s • v) = R₀ s • rat v)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀) :
    ∃ (a : σ₀ → ℕ)
      (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ₀, Fin n₀ × Fin (a s)) → F)),
    (∀ (s : σ₀) (b : Fin (a s)) (f : B₀.variety ⟶ B₀.variety) [IsMonHom f],
      (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩) *
        A₀.trivialExtension.coordinateMatrix C₀ (A₀.trivial_goodParameters C₀ good₀)
          (C₀.pull (fieldEndLift A₀ B₀ iso₀ f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A₀ B₀ iso₀ f))) =
      split₀ ((1 : F) ⊗ₜ[ℚ] R₀ (rationalTensor (fieldEndRing B₀ F)
        (fieldEnd B₀ F f))) s * (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩)) ∧
    (g = ∑ s, n₀ * a s) ∧
    (finrank ℚ D₀ = Fintype.card σ₀ * n₀ ^ 2) ∧
    finrank L (Submodule.span L (Set.range fun x => log₀ (modelInclusion A₀ B₀ iso₀ x))) =
      ∑ s, n₀ * min (a s) (m₀*n₀) ∧
    (∀ x : Fin g → F, (fun i => algebraMap F L (x i)) ∈
      Submodule.span L (Set.range fun y => log₀ (modelInclusion A₀ B₀ iso₀ y)) ↔
      ∀ s, m₀*n₀ < a s → simpleProjection a T s x = 0) ∧
    let U := Submodule.span L (Set.range fun x => log₀ (modelInclusion A₀ B₀ iso₀ x))
    let V := fun x : Fin g → F => (fun i => algebraMap F L (x i)) ∈ U
    g - finrank L U = ∑ s, n₀ * (a s - m₀*n₀) ∧
    (finrank L U = g ↔ ∀ s, a s ≤ m₀*n₀) ∧
    ((∀ x, V x) ↔ ∀ s, a s ≤ m₀*n₀) ∧
    (m₀ = 0 → finrank L U = 0 ∧ ∀ x, V x ↔ x = 0) := by
  classical
  obtain ⟨a,T,hT,hg,hD,hr,hV,_,_⟩ :=
    sectionTwelveFiveRows m₀ n₀ σ₀ P split₀ A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
      rat R₀ transport log₀ norm₀
  refine ⟨a,T,hT,hg,hD,hr,hV,?_⟩
  intro U V
  have total : finrank L U + (∑ s, n₀ * (a s - m₀*n₀)) = g := by
    calc
      _ = (∑ s, n₀ * min (a s) (m₀*n₀)) + (∑ s, n₀ * (a s - m₀*n₀)) :=
        congrArg (fun b => b + (∑ s, n₀ * (a s - m₀*n₀))) hr
      _ = ∑ s, n₀ * a s := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        rw [← Nat.mul_add]
        exact congrArg (n₀ * ·) (by omega)
      _ = g := hg.symm
  refine ⟨by omega, ?_, ?_, ?_⟩
  · constructor
    · intro h s
      have z : (∑ t, n₀ * (a t - m₀*n₀)) = 0 := by omega
      have le := Finset.single_le_sum (f := fun t => n₀ * (a t - m₀*n₀))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      rw [z] at le
      exact Nat.sub_eq_zero_iff_le.mp ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero le)).resolve_left hn.ne')
    · intro h
      exact hr.trans ((Finset.sum_congr rfl (fun s _ =>
        congrArg (n₀ * ·) (min_eq_left (h s)))).trans hg.symm)
  · constructor
    · intro h s
      by_contra! bad
      obtain ⟨x,hx⟩ := simpleProjection_surjective a T s (Matrix.of fun _ _ => (1 : F))
      have he := hx.symm.trans ((hV x).mp (h x) s bad)
      have h1 := congrArg (fun M : Matrix (Fin n₀) (Fin (a s)) F =>
        M ⟨0,hn⟩ ⟨0,by omega⟩) he
      exact one_ne_zero (show (1 : F) = 0 from h1)
    · intro h x
      exact (hV x).mpr (fun s bad => (not_lt_of_ge (h s) bad).elim)
  · intro hm
    refine ⟨hr.trans (by simp [hm]), ?_⟩
    intro x
    constructor
    · intro hx
      apply T.injective
      rw [map_zero]
      funext z
      rcases z with ⟨s,r,c⟩
      have h := (hV x).mp hx s (by rw [hm, zero_mul]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
      exact congrArg (fun M : Matrix (Fin n₀) (Fin (a s)) F => M r c) h
    · rintro rfl
      exact (hV 0).mpr (fun _ _ => map_zero _)

#print axioms n45RowsDefectByPlace
end Q484.Curve
