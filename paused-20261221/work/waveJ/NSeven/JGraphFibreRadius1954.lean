import JGraphFixedExpansion1953
import JPackSevenRadiusGraph

namespace Q484.PackSeven

theorem graphFibreRadius1954 {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {V : Type} [NormedAddCommGroup V]
    {K H I J : Type} [Field K] [Algebra K L] [Fintype H] [Fintype J]
    (Y : V → J → L) (hY : ∀ k, ContinuousAt (fun z => Y z k) 0)
    {c : ℝ} (hc : 0 < c)
    (A : Ideal (MvPolynomial J K)) (B : Ideal (MvPolynomial H K))
    (f g : (MvPolynomial J K ⧸ A) →ₐ[K] (MvPolynomial H K ⧸ B))
    (X Z : I → MvPolynomial H K ⧸ B) (i r : I) :
    let d := fun j => f (Ideal.Quotient.mk A (MvPolynomial.X j)) -
      g (Ideal.Quotient.mk A (MvPolynomial.X j))
    let q := Ideal.Quotient.mkₐ K (Ideal.span (Set.range d))
    ∀ (rep : ((MvPolynomial J K ⧸ A) →ₐ[K]
          ((MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))) →
          I → (MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))
      (a b : ((MvPolynomial H K ⧸ B) ⧸ Ideal.span (Set.range d))ˣ),
      (∀ k, q (X k) = ↑a * rep (q.comp g) k) →
      (∀ k, q (Z k) = ↑b * rep (q.comp f) k) →
      ∃ radius : ℝ, 0 < radius ∧
        ∀ (F : (MvPolynomial H K ⧸ B) →ₐ[K] L) (z : V), ‖z‖ ≤ radius →
        (∀ h, ‖F (Ideal.Quotient.mk B (MvPolynomial.X h))‖ ≤ 1) →
        (∀ j, F (d j) = Y z j - Y 0 j) →
        ‖F (Z r)‖ = 1 → ‖F (X r)‖ ≤ 1 → c ≤ ‖F (X i)‖ →
        c ≤ ‖F (Z i)‖ ∧ F (Z i) ≠ 0 := by
  intro d q rep a b hx hz
  obtain ⟨P, hP⟩ := graphFixedExpansion1953 A B f g X Z i r rep a b hx hz
  obtain ⟨radius, hr, bound⟩ := n7_cross_uniform_closed_parameter (p := p) (H := I)
    (fun (_ : Unit) j => MvPolynomial.map (algebraMap K L) (P j)) Y hY hc
  refine ⟨radius, hr, ?_⟩
  intro F z hball hcoord hd hzr hxr hxi
  refine bound () (fun h => F (Ideal.Quotient.mk B (MvPolynomial.X h)))
    (fun k => F (X k)) (fun k => F (Z k)) i r z hball hcoord ?_ hzr hxr hxi
  have he := hP L F
  rw [map_sub, map_mul, map_mul] at he
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [hd j]
  have hm : (MvPolynomial.eval (fun h : H => F (Ideal.Quotient.mk B (MvPolynomial.X h)))).comp
      (MvPolynomial.map (algebraMap K L)) =
      MvPolynomial.eval₂Hom (algebraMap K L)
        (fun h : H => F (Ideal.Quotient.mk B (MvPolynomial.X h))) := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp
    · intro h
      simp
  exact congrArg (fun u => u * (Y z j - Y 0 j)) (DFunLike.congr_fun hm (P j)).symm

#print axioms graphFibreRadius1954
end Q484.PackSeven
