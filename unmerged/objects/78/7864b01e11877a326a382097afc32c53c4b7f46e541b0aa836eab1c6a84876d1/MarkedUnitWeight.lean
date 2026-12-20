import Q484.HeightFull.MarkedUnitFiniteScale

namespace Q484.Height.MarkedUnit
open NumberField Q484.Local Real

theorem finite_weight {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (α : I → K) (u : J → Kˣ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ H) ∧
        (∀ (v : FinitePlace F) j, |modulus v.val
          (Units.map (algebraMap K F).toMonoidHom (u j))| ≤ f v) ∧
        (∀ (v : InfinitePlace F) j, |modulus (NumberField.place v.embedding)
          (Units.map (algebraMap K F).toMonoidHom (u j))| ≤ g v) ∧
        (∀ (v : FinitePlace F) i, v (algebraMap K F (α i)) ≤ exp (f v)) ∧
        (∀ (v : InfinitePlace F) i, ‖v.embedding (algebraMap K F (α i))‖ ≤ exp (g v)) := by
  classical
  let a : I → Kˣ := fun i => if h : α i = 0 then 1 else Units.mk0 (α i) h
  obtain ⟨H,hH,ext⟩ := finite_scale (Sum.elim u a)
  refine ⟨H,hH,?_⟩
  intro F _ _ _
  obtain ⟨f,g,hf,hg,hcost,fin,arch⟩ := ext F
  have bound (v : AbsoluteValue F ℝ) (i : I) (D : ℝ)
      (h : |modulus v (Units.map (algebraMap K F).toMonoidHom (a i))| ≤ D) :
      v (algebraMap K F (α i)) ≤ exp D := by
    by_cases hz : α i = 0
    · rw [hz,map_zero,map_zero]
      exact (exp_pos _).le
    have he : (a i : K) = α i := by simp [a,hz]
    have hlog := (le_abs_self _).trans h
    unfold modulus at hlog
    change log (v (algebraMap K F (a i : K))) ≤ D at hlog
    rw [he] at hlog
    exact (log_le_iff_le_exp (v.pos ((map_ne_zero (algebraMap K F)).mpr hz))).mp hlog
  exact ⟨f,g,hf,hg,hcost,fun v j => fin v (.inl j),fun v j => arch v (.inl j),
    fun v i => bound v.val i (f v) (fin v (.inr i)),
    fun v i => bound (NumberField.place v.embedding) i (g v) (arch v (.inr i))⟩

#print axioms finite_weight
end Q484.Height.MarkedUnit

