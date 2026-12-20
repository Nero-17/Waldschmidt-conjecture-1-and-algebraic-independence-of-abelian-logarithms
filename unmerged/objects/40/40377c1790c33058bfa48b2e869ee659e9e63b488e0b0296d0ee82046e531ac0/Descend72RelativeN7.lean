import Q484.CrystalFull.Descend72GeometricN7
import Q484.Crystal.TraceRelativeTangent
open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open IsLocalRing
universe u
open scoped TensorProduct
set_option maxHeartbeats 2400000

theorem descend72RelativeN7 {k : Type u} [Field k] {A : Type*} [Ring A]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (α : A) (t n : ℤ) (quadratic : α^2 - (t : A)*α + (n : A) = 0)
    (disc : t^2 < 4*n) (nonScalar : ∀ z : ℤ, α ≠ (z : A))
    {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (ρ : A → (X ⟶ X)) (one : ρ 1 = 𝟙 X)
    (comp : ∀ r s, ρ (r*s) = ρ s ≫ ρ r)
    (v : k → (Spec (.of (DualNumber k)) ⟶ X)) (inj : Function.Injective v)
    (zero : v 0 = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ O)
    (cover : ∀ P : Spec (.of (DualNumber k)) ⟶ X,
      P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O → ∃ x, v x = P)
    (linear : ∀ r, ∃ a : k, ∀ x, v x ≫ ρ r = v (a*x))
    (add : ∀ r s x y, v 1 ≫ ρ r = v x → v 1 ≫ ρ s = v y →
      v 1 ≫ ρ (r+s) = v (x+y)) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (m = 0 ∨ m = 1) ∧
      (∀ z : ℤ, α+(m : A) ≠ (z : A)) ∧
      ρ (α+(m : A)) ≫ ρ ((t : A)-α+(m : A)) = ρ ((m^2+t*m+n : ℤ) : A) ∧
      ∀ (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    {D H : Type u} [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] [Module.Finite k D]
    (η : D →ₐ[k] k) (β : D →ₐ[k] H)     (ι : Spec (.of D) ⟶ X) [Mono ι]
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (kernel : ι ≫ ρ ((t : A)-α+(m : A)) = ι ≫ b ≫ O)
    (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (d : D →ₐ[k] D ⊗[k] D) (μ : H →ₐ[k] H ⊗[k] H)
    (counit : ∀ r, o (β r) = η r)
    (inv : ∀ r, j (β r) = β (i r)) (invol : ∀ r, i (i r) = r)
    (inv_unit : ∀ r, η (i r) = η r)
    (comul : ∀ r, μ (β r) = Algebra.TensorProduct.map β β (d r))
    (mul_unit : ∀ r, Algebra.TensorProduct.lift η η (fun _ _ => mul_comm _ _) (d r) = η r)
    (c : k →+* B ⧸ (maximalIdeal B).map (algebraMap B B))
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R))
    (sc : ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b))
    (unitRed : ∀ y, traceClosedInduced B ε (q y) = c (o y))
    (invRed : ∀ y, traceClosedInduced B S (q y) = q (j y))
    (mulRed : ∀ y, traceClosedInduced B Δ (q y) = traceClosedTensor B q sc (μ y)),
    ∃ a : R, IsIdempotentElem a ∧
      Module.Finite B (R ⧸ Ideal.span ({1-a} : Set R)) ∧
      Module.Free B (R ⧸ Ideal.span ({1-a} : Set R)) ∧
      (∀ (T : Type*) [CommRing T] [Algebra B T],
        algebraMap B T (ε a) = 1 ∧
        (∀ x : R →ₐ[B] T, x a = 1 → x (S a) = 1) ∧
        (∀ x y : R →ₐ[B] T, x a = 1 → y a = 1 →
          Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ a) = 1) ∧
        (∀ x : R →ₐ[B] T, x a = 1 ↔ ∃! y : (R ⧸ Ideal.span ({1-a} : Set R)) →ₐ[B] T,
          y.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-a} : Set R))) = x)) ∧
      ∀ (T : Type*) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
        v (q.symm (traceClosedMap B R a)) = 1 ↔ v.comp β = (Algebra.ofId k T).comp η := by
  obtain ⟨m,hpos,hm,hns,hcomp,ht⟩ :=
    descend72GeometricN7 p α t n quadratic disc nonScalar b O ρ one comp v inj zero cover linear add
  refine ⟨m,hpos,hm,hns,hcomp,?_⟩
  intro B _ _ _ R _ _ _ _ ε S Δ D H _ _ _ _ _ η β ι _ hι unit kernel
  exact trace_relative_kernel_of_tangent B ε S Δ η β b O ι hι unit
    (ρ ((t : A)-α+(m : A))) kernel ht

#print axioms descend72RelativeN7
end Q484.Crystal
