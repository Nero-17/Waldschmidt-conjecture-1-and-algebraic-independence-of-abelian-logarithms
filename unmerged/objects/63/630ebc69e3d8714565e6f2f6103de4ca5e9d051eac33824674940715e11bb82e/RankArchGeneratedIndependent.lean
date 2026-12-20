import Q484.HeightFull.MarkedIndependentOrder
namespace Q484.HeightFull
open scoped Classical
variable {I G B A X Y : Type} [Fintype I] [AddCommGroup G] [AddCommGroup B]
    [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y]

theorem rankArchGeneratedIndependent {points : I → X} (ind : LinearIndependent ℤ points)
    (φ₀ : Y →+ X) (sur : Function.Surjective φ₀)
    (extend : Y →+ B) (inj : Function.Injective extend)
    (φ : B ≃+ A) (π : I → G →+ B) (R : G)
    (base : ∀ i, π i R = extend (Function.surjInv sur (points i))) :
    (∀ i (m : ℤ), m • π i R = 0 → m = 0) ∧
    (∀ i, φ (π i R) ≠ 0) ∧
    (∀ j, φ (extend (Function.surjInv sur (points j))) ≠ 0) ∧
    ∀ i j, φ (π i R) + φ (extend (Function.surjInv sur (points j))) ≠ 0 := by
  have free (i : I) (m : ℤ) (h : m • π i R = 0) : m = 0 := by
    rw [base,← map_zsmul,(map_eq_zero_iff extend inj)] at h
    have hm := congrArg φ₀ h
    rw [map_zsmul,Function.surjInv_eq sur,map_zero] at hm
    exact Classical.byContradiction fun hn => markedIndependentZsmul ind i m hn hm
  have hr (i : I) : φ (π i R) ≠ 0 := by
    apply (map_ne_zero_iff φ φ.injective).mpr
    exact fun eq => one_ne_zero (free i 1 (by rw [eq,smul_zero]))
  refine ⟨free,hr,fun j => by rw [← base]; exact hr j,?_⟩
  intro i j h
  rw [← map_add,(map_eq_zero_iff φ φ.injective),base,← map_add,
    (map_eq_zero_iff extend inj)] at h
  have he := congrArg φ₀ h
  rw [map_add,Function.surjInv_eq sur,Function.surjInv_eq sur,map_zero] at he
  let a := fun k : I => (if k = i then (1 : ℤ) else 0) + (if k = j then 1 else 0)
  have eq : ∑ k, a k • points k = 0 := by
    simp only [a,add_smul,Finset.sum_add_distrib,ite_smul,one_smul,zero_smul]
    simpa using he
  have hi := Fintype.linearIndependent_iff.mp ind a eq i
  by_cases hij : i = j <;> norm_num [a,hij] at hi
#print axioms rankArchGeneratedIndependent
end Q484.HeightFull
