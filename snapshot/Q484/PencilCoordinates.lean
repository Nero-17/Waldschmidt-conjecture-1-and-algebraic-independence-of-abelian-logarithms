import Q484.HeightFull.Rank65PencilOfJoint

open scoped TensorProduct
namespace Q484.Height

/-- In the ordered de Rham basis (ω,η), evaluate the alternating product
of the regulator and η+cω.  The evaluations determine the vector itself. -/
theorem rank65DeRhamVector {I G T F D : Type} [LinearOrder I] [Fintype I] [Nonempty I]
    [AddCommGroup G] {p : ℕ} [Fact p.Prime] [Field T] [Field F]
    [Algebra F T] [Algebra ℚ_[p] T] [AddCommGroup D] [Module ℚ_[p] D]
    (dr : Module.Basis Bool ℚ_[p] D)
    (P : I → G) (q : G →+ ℚ_[p]) (h : G → ℚ_[p])
    (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (linear : (ℚ_[p] ⊗[ℤ] G) →ₗ[ℚ_[p]] ℚ_[p])
    (hB : ∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y)
    (hlin : ∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x)
    (hs : ∀ x y, heightPolar h x y = heightPolar h y x)
    (joint : AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p] T (q (P i)))
        (fun z : PairIndex I => algebraMap ℚ_[p] T
          (heightPolar h (P z.val.1) (P z.val.2)))))
    (basis : Module.Basis I ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (hb : ∀ i, basis i = (1 : ℚ_[p]) ⊗ₜ[ℤ] P i) :
    let M := LinearMap.BilinForm.toMatrix basis B
    let v := fun i => linear (basis i)
    let R := M.det • dr false - dotProduct v (M.adjugate.mulVec v) • dr true
    (∀ x : D, (∀ c : ℚ_[p],
      dr.repr x false * dr.repr (dr true + c • dr false) true -
      dr.repr (dr true + c • dr false) false * dr.repr x true =
        (M + c • Matrix.vecMulVec v v).det) ↔ x = R) ∧
    AlgebraicIndependent F (fun i => algebraMap ℚ_[p] T (dr.repr R i)) ∧
    Transcendental F (algebraMap ℚ_[p] T (dr.repr R false / dr.repr R true)) ∧
    ∀ c : ℚ_[p], ¬ (B + c • linear.smulRight linear).Nondegenerate ↔
      c = dr.repr R false / dr.repr R true := by
  intro M v R
  obtain ⟨characterize, independent, trans, singular⟩ :=
    rank65PencilOfJoint P q h B linear hB hlin hs joint basis hb
  have coords : (fun i => dr.repr R i) =
      (fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det) := by
    funext i
    cases i <;> simp [R, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have eq := characterize (fun i => dr.repr x i)
    rw [← coords] at eq
    have dir₁ (c : ℚ_[p]) : dr.repr (dr true + c • dr false) true = 1 := by
      simp [Finsupp.single_apply]
    have dir₂ (c : ℚ_[p]) : dr.repr (dr true + c • dr false) false = c := by
      simp [Finsupp.single_apply]
    simp only [dir₁, dir₂, mul_one]
    exact eq.trans ⟨fun hx => dr.repr.injective (Finsupp.ext (congrFun hx)),
      fun hx => by rw [hx]⟩
  · simp_rw [show ∀ i, dr.repr R i =
        (if i then -dotProduct v (M.adjugate.mulVec v) else M.det) from congrFun coords]
    exact independent
  · rw [congrFun coords false, congrFun coords true]
    exact trans
  · rw [congrFun coords false, congrFun coords true]
    exact singular

end Q484.Height
